import Results.OperatorGraphPolynomial
import Results.WeightCorrection
import Results.WeakGrowth

noncomputable section
namespace PolarVolumes.PolyCore
open Area GoodCone Transverse Label Set Gap
open PentagonToric (Vec)
open scoped ContDiff Matrix
abbrev Mat := Matrix I I ℝ

def entries (A : End2) : Mat := LinearMap.toMatrix' A.toLinearMap

lemma entries_apply (A : End2) (i j : I) : entries A i j = A (Pi.single j 1) i := by
  simp [entries,LinearMap.toMatrix'_apply]

lemma scalar (c : ℝ) : (fun _ : Plane => c) ∈ poly := poly.algebraMap_mem c

lemma entry_smooth {A : Plane → End2} {y : Plane} (h : ContDiffAt ℝ ∞ A y) (i j : I) :
    ContDiffAt ℝ ∞ (fun x => entries (A x) i j) y := by
  simp only [entries_apply]
  exact (show ContDiff ℝ ∞ (fun u : Plane => u i) from contDiff_apply ℝ _ _).contDiffAt.comp y
    (h.clm_apply (contDiffAt_const (c:=Pi.single j 1)))

variable {ι : Type}
lemma rec_smooth {y : Plane} (J : Plane → End2) (a : ι → Plane)
    (c : Plane → ι → ℝ) (h : ContDiffAt ℝ ∞ J y) (hc : ∀ i, ContDiffAt ℝ ∞ (fun x => c x i) y)
    (l : List ι) : ContDiffAt ℝ ∞ (fun x => (expand (J x) a (c x) l).den) y ∧
      ContDiffAt ℝ ∞ (fun x => (expand (J x) a (c x) l).num) y ∧
      ContDiffAt ℝ ∞ (fun x => (expand (J x) a (c x) l).disc) y := by
  induction l with
  | nil =>
    refine ⟨contDiffAt_const,h,?_⟩
    simp only [expand,det_two]
    have he := entry_smooth h
    simp only [entries_apply] at he
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  | cons i l ih =>
    have mix (A : Plane → End2) (B : End2) (ha : ContDiffAt ℝ ∞ A y) :
        ContDiffAt ℝ ∞ (fun x => crossDet (A x) B) y := by
      have hu := entry_smooth ha
      simp only [entries_apply] at hu
      exact (((((hu 0 0).mul contDiffAt_const).add ((hu 1 1).mul contDiffAt_const)).sub
        ((hu 0 1).mul contDiffAt_const)).sub ((hu 1 0).mul contDiffAt_const))
    exact ⟨(hc i).mul ih.1, ((hc i).smul ih.2.1).add (ih.1.smul contDiffAt_const),
      ((hc i).mul ih.2.2).add (mix _ _ ih.2.1)⟩

lemma rec_poly (a : ι → Plane) (c : Plane → ι → ℝ)
    (hc : ∀ i, (fun x => c x i) ∈ poly) (l : List ι) :
    (fun x => (expand 0 a (c x) l).den) ∈ poly ∧
    ∀ i j, (fun x => entries (expand 0 a (c x) l).num i j) ∈ poly := by
  simp only [entries_apply]
  induction l with
  | nil =>
    simp only [expand,zero_apply,Pi.zero_apply]
    exact ⟨scalar 1,fun _ _ => scalar 0⟩
  | cons k l ih =>
    refine ⟨poly.mul_mem (hc k) ih.1,fun i j => ?_⟩
    simp only [expand,add_apply,smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact poly.add_mem (poly.mul_mem (hc k) (ih.2 i j)) (poly.mul_mem ih.1 (scalar _))

lemma rec_affine (J : End2) (a : ι → Plane) (c : ι → ℝ) (l : List ι) :
    (expand J a c l).den = (l.map c).prod ∧
    (expand J a c l).num = (expand 0 a c l).num + (l.map c).prod • J := by
  induction l with
  | nil => simp [expand]
  | cons k l ih =>
    have e : (expand 0 a c l).den = (l.map c).prod := by
      clear ih
      induction l with
      | nil => rfl
      | cons i l hi => simp [expand,hi]
    simp only [expand,List.map_cons,List.prod_cons,ih.1,ih.2,e,smul_add,mul_smul]
    exact ⟨trivial,add_right_comm _ _ _⟩

variable [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane)

omit [Fintype ι] in
lemma label_poly (i : ι) : (fun x => ℓ v z x i) ∈ poly := by
  unfold ℓ form Transverse.lift dot
  dsimp
  repeat' first | apply poly.add_mem | apply poly.mul_mem | apply poly.neg_mem | exact scalar _ | exact coordinate _

def den (y : Plane) := 9 * ∏ i, ℓ v z y i

def headM (y : Plane) : Mat :=
  (3:ℝ) • (entries (Weight.num v F z (fun _ => 0) y)).adjugate

def invM (k : Plane → Plane) (y : Plane) : Mat :=
  (3 / Weight.disc v F z (fderiv ℝ k) y) •
    (entries (Weight.num v F z (fderiv ℝ k) y)).adjugate

lemma den_poly : den v z ∈ poly := by
  refine poly.mul_mem (scalar 9) ?_
  rw [show (fun x => ∏ i, ℓ v z x i) = ∏ i, (fun x => ℓ v z x i) by
    funext x; simp [Finset.prod_apply]]
  exact poly.prod_mem fun i _ => label_poly v z i

lemma head_poly (i j : I) : (fun y => headM v F z y i j) ∈ poly := by
  have h := (rec_poly (normal F z) (ℓ v z) (label_poly v z) Finset.univ.toList).2
  fin_cases i <;> fin_cases j <;>
    simp [headM,Weight.num,Matrix.adjugate_fin_two] <;>
    first | exact poly.mul_mem (scalar 3) (h _ _) | exact poly.neg_mem (poly.mul_mem (scalar 3) (h _ _))

lemma inv_smooth (k : Plane → Plane) {y : Plane} (hk : ContDiffAt ℝ ∞ k y)
    (hd : 0 < Weight.disc v F z (fderiv ℝ k) y) :
    ContDiffAt ℝ ∞ (Weight.disc v F z (fderiv ℝ k)) y ∧
    ∀ i j, ContDiffAt ℝ ∞ (fun x => invM v F z k x i j) y := by
  have hJ : ContDiffAt ℝ ∞ (fun x => (3:ℝ) • fderiv ℝ k x) y :=
    (contDiffAt_const (c:=(3:ℝ))).smul (hk.fderiv_right (by simp))
  obtain ⟨_,hn,he⟩ := rec_smooth _ (normal F z) (ℓ v z) hJ
    (fun i => (smooth ⟨_,label_poly v z i⟩).contDiffAt) Finset.univ.toList
  change ContDiffAt ℝ ∞ (Weight.disc v F z (fderiv ℝ k)) y at he
  change ContDiffAt ℝ ∞ (Weight.num v F z (fderiv ℝ k)) y at hn
  have hs := (contDiffAt_const (c:=(3:ℝ))).div he hd.ne'
  refine ⟨he,fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [invM,Matrix.adjugate_fin_two] <;>
    first | exact hs.mul (entry_smooth hn _ _) | exact (hs.mul (entry_smooth hn _ _)).neg

#print axioms head_poly
#print axioms den_poly
#print axioms inv_smooth
end PolarVolumes.PolyCore

import Results.CMoveSup
import Results.HomogeneousJacobian
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

lemma smooth_product {ι : Type} (s : Finset ι) (f : ι → (Z →L[ℝ] Z) → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun L => ∏ i ∈ s, f i L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c:=(1:ℝ)) (𝕜:=ℝ) (n:=∞) (E:=Z →L[ℝ] Z))
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (hf i).mul ih

theorem smooth_det : ContDiff ℝ ∞ (fun D : Z →L[ℝ] Z => D.det) := by
  let b := Module.finBasis ℝ Z
  have he (D : Z →L[ℝ] Z) : D.det = (LinearMap.toMatrix b b D.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [he,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply smooth_product
  intro i
  simp only [LinearMap.toMatrix_apply]
  change ContDiff ℝ ∞ (fun D : Z →L[ℝ] Z => b.coord (σ i) (D (b i)))
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply contDiff_const)

def rows (L : Z →L[ℝ] Z) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => realVec (L (axis j)) i

lemma rows_smooth (i j : Idx) : ContDiff ℝ ∞ (fun L : Z →L[ℝ] Z => rows L i j) := by
  have he : ContDiff ℝ ∞ (fun L : Z →L[ℝ] Z => L (axis j)) :=
    contDiff_id.clm_apply contDiff_const
  have hc := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℂ) i.1).contDiff.comp he
  simp only [rows,Matrix.of_apply,realVec]
  split
  · exact Complex.reCLM.contDiff.comp hc
  · exact Complex.imCLM.contDiff.comp hc

lemma rows_id : rows (ContinuousLinearMap.id ℝ Z) = 1 := by
  ext i j
  change realVec (axis j) i = _
  simp [axis_single,Pi.single_apply,Matrix.one_apply]

#print axioms smooth_det
#print axioms rows_smooth

variable {C : Z → Block} {s : ℝ}

def transport (C : Z → Block) (χ : Z → ℝ) (h z : Z) : Block :=
  let B := rows (jac χ h z).inverse
  (jac χ h z).det • (B * C (move χ h z) * Bᵀ)

def raw (C : Z → Block) (s : ℝ) (χ : Z → ℝ) : Option Idx → Option Idx → Z × Z → ℝ
  | none, none, p => -s * ((jac χ p.1 p.2).det - 1)
  | some i, some j, p => transport C χ p.1 p.2 i j - C p.2 i j
  | _, _, _ => 0

def actual (C : Z → Block) (s : ℝ) (χ : Z → ℝ) (h : Z) : Perturbation :=
  fun i j => Slice (raw C s χ i j) h

lemma raw_zero (i j : Option Idx) (z : Z) : raw C s χ i j (0,z) = 0 := by
  cases i <;> cases j <;> simp [raw,transport,jac_zero,det_id,rows_id,move]

lemma raw_outside (ht : Test V χ) (i j : Option Idx) (h z : Z) (hz : z ∉ tsupport χ) :
    raw C s χ i j (h,z) = 0 := by
  cases i <;> cases j <;> simp [raw,transport,jac_fixed h hz,det_id,rows_id,move_fixed ht h hz]

lemma smooth_raw (ht : Test V χ) (hc : SmoothCoeff V C)
    (i j : Option Idx) (p : Z × Z)
    (hp : move χ p.1 ⁻¹' V = V) (he : (jac χ p.1 p.2).IsInvertible) :
    ContDiffAt ℝ ∞ (raw C s χ i j) p := by
  by_cases hz : p.2 ∈ tsupport χ
  swap
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    have he : ∀ᶠ y : Z × Z in 𝓝 p, y.2 ∉ tsupport χ :=
      continuousAt_snd.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)
    filter_upwards [he] with y hy
    exact raw_outside ht _ _ _ _ hy
  have hv := ht.inside hz
  have hm : move χ p.1 p.2 ∈ V := hp.symm.subset hv
  have hd := (smooth_det.comp (jac_smooth ht)).contDiffAt (x:=p)
  have hi := he.contDiffAt_map_inverse (n:=∞) |>.comp p (jac_smooth ht).contDiffAt
  have hr (a b : Idx) : ContDiffAt ℝ ∞ (fun q : Z × Z =>
      rows (jac χ q.1 q.2).inverse a b) p :=
    (rows_smooth a b).contDiffAt.comp p hi
  cases i <;> cases j
  · exact contDiffAt_const.mul (hd.sub contDiffAt_const)
  · exact contDiffAt_const
  · exact contDiffAt_const
  rename_i i j
  change ContDiffAt ℝ ∞ (fun q : Z × Z => transport C χ q.1 q.2 i j - C q.2 i j) p
  simp only [transport,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  refine (hd.mul (ContDiffAt.sum (fun k _ => (ContDiffAt.sum (fun l _ => ?_)).mul (hr j k)))).sub
    ((hc _ hv i j).comp p contDiffAt_snd)
  have HD := (hc (move χ p.1 p.2) hm l k).comp p (f:=fun q : Z × Z => move χ q.1 q.2) (move_smooth ht).contDiffAt
  exact (hr i l).mul HD

theorem actual_family (ht : Test V χ) (hc : SmoothCoeff V C) (s : ℝ) :
    actual C s χ 0 = 0 ∧
    (∀ i j, ContDiffAt ℝ 6 (fun h => actual C s χ h i j) 0) ∧
    (∀ᶠ h in 𝓝 (0:Z), ∀ i j z, actual C s χ h i j z = raw C s χ i j (h,z)) := by
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (localized_translation ht)
  have HS (i j : Option Idx) : CompactSmooth U (tsupport χ) (raw C s χ i j) := by
    refine ⟨ho,ht.compact,?_,fun h _ => raw_outside ht i j h⟩
    intro p hp
    obtain ⟨T,hT,_,_,he,_,hm,_⟩ := hU hp
    rw [hT] at hm
    exact smooth_raw ht hc i j p hm (he p.2)
  refine ⟨?_,?_,?_⟩
  · funext i j
    ext z
    exact ((HS i j).eval h0 z).trans (raw_zero i j z)
  · intro i j
    change ContDiffAt ℝ 6 (Slice (raw C s χ i j)) 0
    simpa using ((HS i j).regular 6).contDiffAt (ho.mem_nhds h0)
  filter_upwards [ho.mem_nhds h0] with h hh
  exact fun i j => (HS i j).eval hh

#print axioms actual_family



variable {M : ℝ}
def gradSlot (u : Ambient V) (z : Z) : Idx → ℝ := fun i => u (some i) z

def energy (C : Z → Block) (s : ℝ) (u v : Ambient V) (z : Z) :=
  gradSlot v z ⬝ᵥ C z *ᵥ gradSlot u z - s * (v none z * u none z)

def perturb (A : Perturbation) (u v : Ambient V) (z : Z) :=
  ∑ i, ∑ j, (v i z * A i j z) * u j z

lemma int_piece (ho : IsOpen V) (u v : Scalar V) {c : Z → ℝ}
    (hc : ContinuousOn c V) (hM : ∀ z ∈ V, |c z| ≤ M) :
    Integrable (fun z => (v z * c z) * u z) (volume.restrict V) := by
  obtain ⟨T,hT⟩ := multiplier ho c hc hM
  apply (L2.integrable_inner (𝕜:=ℝ) (T u) v).congr
  filter_upwards [hT u] with z hz
  rw [hz,Real.inner_apply]
  ring

theorem int_energy (ho : IsOpen V) (hc : SmoothCoeff V C)
    (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M) (s : ℝ) (u v : Ambient V) :
    Integrable (energy C s u v) (volume.restrict V) ∧
    value C s u v = ∫ z in V, energy C s u v z := by
  have hi (i j : Idx) := int_piece ho (u (some j)) (v (some i)) (c:=fun z => C z i j)
    (fun z hz => (hc z hz i j).continuousAt.continuousWithinAt) (M:=M) (fun z hz => hM z hz i j)
  have hj (i : Idx) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  have hk := integrable_finsetSum Finset.univ (fun i _ => hj i)
  have he : energy C s u v = fun z =>
      (∑ i : Idx, ∑ j : Idx, (v (some i) z * C z i j) * u (some j) z) -
      s * ⟪u none z,v none z⟫ := by
    funext z
    simp only [energy,gradSlot,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,Real.inner_apply]
    ring
  have hl := (L2.integrable_inner (𝕜:=ℝ) (u none) (v none)).const_mul s
  rw [he]
  refine ⟨hk.sub hl,?_⟩
  rw [value,integral_sub hk hl,integral_const_mul,L2.inner_def,
    integral_finsetSum _ (fun i _ => hj i)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]

theorem int_delta (ho : IsOpen V) (A : Perturbation) (u v : Ambient V) :
    Integrable (perturb A u v) (volume.restrict V) ∧
    delta A u v = ∫ z in V, perturb A u v z := by
  have hi (i j : Option Idx) := int_piece ho (u j) (v i) (c:=A i j)
    (A i j).continuous.continuousOn (M:=‖A i j‖) (fun z _ => (A i j).norm_coe_le_norm _)
  have hj (i : Option Idx) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hj i),?_⟩
  rw [delta,show (∫ z in V, perturb A u v z) = _ from integral_finsetSum _ (fun i _ => hj i)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]

#print axioms int_energy
#print axioms int_delta

end PolarVolumes.LocalLift.Sobolev.Dirichlet

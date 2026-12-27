import Results.WeakCoefficients

noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory GoodCone Transverse Label Set Gap Filter Topology
open PentagonToric (Vec)
open scoped ContDiff Matrix

variable {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z))

lemma entries_smul (A : End2) (c : ℝ) : entries (c • A) = c • entries A := by
  ext i j
  simp [entries_apply]

lemma entries_add (A B : End2) : entries (A+B) = entries A + entries B := by
  ext i j
  simp [entries_apply]

lemma adjugate_add (A B : Mat) : (A+B).adjugate = A.adjugate + B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,add_comm]

lemma adjugate_smul (A : Mat) (c : ℝ) : (c • A).adjugate = c • A.adjugate := by
  rw [Matrix.adjugate_smul]
  simp

include hv hd in
lemma label_inverse (y : Plane) (hy : y ∈ interior (body v z)) :
    invM v F z k y = (entries (Weight.M v F z (fderiv ℝ k) y))⁻¹ := by
  have hD : 0 < ∏ i, ℓ v z y i := Finset.prod_pos fun i _ => signs v F z hv hy i
  have hM := Weight.det_pos v F z (fderiv ℝ k) hv hd y hy
  have he (U : End2) : (entries U).det = U.det := LinearMap.det_toMatrix' _
  obtain ⟨hn,hδ⟩ := Weight.spec v F z (fderiv ℝ k) hv y hy
  rw [invM,hn,hδ,entries_smul,adjugate_smul,smul_smul,Matrix.inv_def,he,Ring.inverse_eq_inv]
  congr 1
  field_simp
  ring

include hv dh dk hd height hk in
theorem label_hm {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    Directional φ U.q → ∀ x, invM v F z k (U.q x) = hm φ x := by
  intro U hg x
  have he : fderiv ℝ U.g (U.q x) = Weight.M v F z (fderiv ℝ k) (U.q x) :=
    Weight.hessian v F z k hv dk _ (U.mem x)
  rw [label_inverse v F z hv k hd _ (U.mem x),← he,entries,Weight.inverse_legendre]
  ext i j
  change LinearMap.toMatrix' (fderiv ℝ U.q x).toLinearMap i j = Hess φ x i j
  rw [Hess,show Gap.D i φ = fun a => U.q a i from funext (directional_D hφ hg i)]
  unfold Gap.D
  exact (DFunLike.congr_fun
    ((hasFDerivAt_apply (𝕜 := ℝ) i (U.q x)).comp x (U.differentiable_q x).hasFDerivAt).fderiv _).symm

omit [Fintype ι] in
include dh dk in
lemma label_symmetric (y : Plane) (hy : y ∈ interior (body v z)) (i j : I) :
    entries (fderiv ℝ k y) i j = entries (fderiv ℝ k y) j i := by
  have g : ∀ᶠ x in 𝓝 y, HasFDerivAt h ((cotL ∘ k) x) x := by
    filter_upwards [isOpen_interior.eventually_mem hy] with x hx using dh x (interior_subset hx)
  have hs (a b : Plane) : dot (fderiv ℝ k y a) b = dot (fderiv ℝ k y b) a :=
    second_derivative_symmetric_of_eventually_of_real g
      (cotL.hasFDerivAt.comp y ((dk _ (interior_subset hy)).differentiableAt (by simp)).hasFDerivAt) a b
  have e := hs (Pi.single j 1) (Pi.single i 1)
  fin_cases i <;> fin_cases j <;> simp [entries_apply,dot] at e ⊢ <;> exact e

include hd in
lemma label_head (y : Plane) (hy : y ∈ body v z) :
    headM v F z y = Weight.disc v F z (fderiv ℝ k) y • invM v F z k y -
      den v z y • (entries (fderiv ℝ k y)).adjugate := by
  have he : Weight.num v F z (fderiv ℝ k) y = Weight.num v F z (fun _ => 0) y +
      (∏ i, ℓ v z y i) • ((3:ℝ) • fderiv ℝ k y) := by
    simpa [Weight.num] using (rec_affine ((3:ℝ) • fderiv ℝ k y) (normal F z)
      (ℓ v z y) Finset.univ.toList).2
  rw [headM,invM,smul_smul,mul_div_cancel₀ _ (hd _ hy).ne',he,entries_add,entries_smul,
    entries_smul,adjugate_add,adjugate_smul,adjugate_smul,smul_add,smul_smul,smul_smul,den]
  rw [show 3 * (∏ i, ℓ v z y i) * 3 = 9 * ∏ i, ℓ v z y i by ring,add_sub_cancel_right]

include hv hd in
lemma label_determinant (y : Plane) (hy : y ∈ interior (body v z)) :
    den v z y = Weight.disc v F z (fderiv ℝ k) y * (invM v F z k y).det := by
  have he (U : End2) : (entries U).det = U.det := LinearMap.det_toMatrix' _
  rw [label_inverse v F z hv k hd _ hy,Matrix.det_nonsing_inv,he,Ring.inverse_eq_inv,
    (Weight.spec v F z (fderiv ℝ k) hv y hy).2,mul_assoc,
    mul_inv_cancel₀ (Weight.det_pos v F z (fderiv ℝ k) hv hd y hy).ne',mul_one]
  rfl

include hv dh dk hd in
theorem label_identities (y : Plane) (hy : y ∈ interior (body v z)) :
    headM v F z y = Weight.disc v F z (fderiv ℝ k) y • invM v F z k y -
      den v z y • (entries (fderiv ℝ k y)).adjugate ∧
    den v z y = Weight.disc v F z (fderiv ℝ k) y * (invM v F z k y).det ∧
    ∀ i j, entries (fderiv ℝ k y) i j = entries (fderiv ℝ k y) j i :=
  ⟨label_head v F z k hd y (interior_subset hy),
    label_determinant v F z hv k hd y hy,label_symmetric v z h k dh dk y hy⟩

#print axioms label_inverse
#print axioms label_hm
#print axioms label_symmetric
#print axioms label_head
#print axioms label_determinant
#print axioms label_identities
end PolarVolumes.PolyCore
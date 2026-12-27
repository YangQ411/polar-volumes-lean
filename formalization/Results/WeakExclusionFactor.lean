import Results.PathOperator

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace

theorem cotNorm_adjugate (Y : Label.End2) (α : DualPlane) :
    let A := (LinearMap.toMatrix' Y.toLinearMap)⁻¹
    cotNorm Y α = A 0 0 * (α (Gap.e 0))^2 +
      2 * A 0 1 * α (Gap.e 0) * α (Gap.e 1) + A 1 1 * (α (Gap.e 1))^2 := by
  simp [cotNorm, first, second, e₀, e₁, Gap.e, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv, LinearMap.det_toMatrix', LinearMap.toMatrix'_apply, div_eq_mul_inv]
  ring

/-- The quadratic form in the smooth Bochner estimate equals the norm of
the actual weighted differential factor. The Hessian is in primal variables. -/
theorem legendre_factor {K : Set Plane} {φ : Plane → ℝ} (U : Barrier K)
    (hφ : ContDiff ℝ ∞ φ) (hd : Directional φ U.q)
    {W : Plane → DualPlane →L[ℝ] ℂ}
    (hf : ∀ y ∈ interior K, ∀ α, ‖W y α‖^2 = cotNorm (fderiv ℝ U.g y) α)
    (x : Plane) (α : DualPlane) :
    ‖W (U.q x) α‖^2 = Q φ x (fun i => α (Gap.e i)) := by
  have hh (i j : Gap.I) : Hess φ x i j =
      LinearMap.toMatrix' (fderiv ℝ U.q x).toLinearMap i j := by
    rw [Hess,show Gap.D i φ = fun a => U.q a i from funext (directional_D hφ hd i)]
    unfold Gap.D
    exact DFunLike.congr_fun
      ((hasFDerivAt_apply (𝕜 := ℝ) i (U.q x)).comp x (U.differentiable_q x).hasFDerivAt).fderiv _
  have he : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  rw [hf _ (U.mem x),cotNorm_adjugate]
  simp only [Weight.inverse_legendre U x, Q, Fin.sum_univ_two, he]
  simp only [hh]
  ring

open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

/-- Specialization to the smooth correction and cleared determinant used
for the second path, without any weak regularity input. -/
theorem path_factor (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) {φ : Plane → ℝ} {W : Plane → DualPlane →L[ℝ] ℂ}
    (hf : ∀ y ∈ interior (body v z), ∀ α,
      ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    ContDiff ℝ ∞ φ → Directional φ U.q →
    ∀ (x : Plane) (α : DualPlane), ‖W (U.q x) α‖^2 = Q φ x (fun i => α (Gap.e i)) := by
  intro U hφ hg
  refine legendre_factor U hφ hg ?_
  intro y hy α
  change ‖W y α‖^2 = cotNorm (fderiv ℝ (Weight.grad v F z k) y) α
  rw [Weight.hessian v F z k hv dk y hy,hf y hy]

#print axioms cotNorm_adjugate
#print axioms legendre_factor
#print axioms path_factor
end PolarVolumes.Linearization.Model

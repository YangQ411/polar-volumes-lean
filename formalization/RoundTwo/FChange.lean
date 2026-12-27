import RoundTwo.FMetric
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Absolute metric densities on chart overlaps -/
noncomputable section
namespace RoundTwo.FMetric
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem density_pullback (G D : Matrix ι ι ℝ) :
    density (Dᵀ * G * D) = ENNReal.ofReal |D.det| * density G := by
  have h : (Dᵀ * G * D).det = D.det ^ 2 * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  unfold density
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def differentialMatrix (b : Module.Basis ι ℝ E) (T : E →L[ℝ] E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b b T.toLinearMap

theorem differentialMatrix_det (b : Module.Basis ι ℝ E) (T : E →L[ℝ] E) :
    (differentialMatrix b T).det = T.det :=
  LinearMap.det_toMatrix b T.toLinearMap

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] (b : Module.Basis ι ℝ E)
    {s U : Set E} {f : E → E} {f' : E → E →L[ℝ] E}

/-- The Jacobian rule for metric densities on any Borel part of a transition domain. -/
theorem density_image (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hi : InjOn f s)
    (G : E → Matrix ι ι ℝ) :
    (∫⁻ y in f '' s, density (G y) ∂μ) =
      ∫⁻ x in s, density ((differentialMatrix b (f' x))ᵀ * G (f x) *
        differentialMatrix b (f' x)) ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hd hi]
  simp only [density_pullback, differentialMatrix_det]

/-- In coordinates related by an injective C¹ map, a metric and its pullback
assign the same mass to corresponding Borel pieces, with no orientation choice. -/
theorem density_transition (hU : IsOpen U) (hs : MeasurableSet s) (hsub : s ⊆ U)
    (hd : ContDiffOn ℝ 1 f U) (hi : InjOn f U)
    (G H : E → Matrix ι ι ℝ)
    (hp : ∀ x ∈ U, H x = (differentialMatrix b (fderiv ℝ f x))ᵀ * G (f x) *
      differentialMatrix b (fderiv ℝ f x)) :
    (∫⁻ y in f '' s, density (G y) ∂μ) = ∫⁻ x in s, density (H x) ∂μ := by
  have h : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := by
    intro x hx
    have hxU := hsub hx
    exact ((hd.differentiableOn_one x hxU).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt.hasFDerivWithinAt
  rw [density_image μ b hs h (hi.mono hsub) G]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact congrArg density (hp x (hsub hx)).symm

end RoundTwo.FMetric
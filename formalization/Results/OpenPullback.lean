import Results.OpenLevi
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 450000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first-jet term is indispensable for a nonlinear real change of chart. -/
theorem hessian_pullback {φ : E → F} {f : F → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f (φ x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ φ)) x v w =
      fderiv ℝ f (φ x) (fderiv ℝ (fderiv ℝ φ) x v w) +
      fderiv ℝ (fderiv ℝ f) (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) := by
  have hv := hφ.differentiableAt (by decide)
  have a : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have b : DifferentiableAt ℝ (fderiv ℝ f) (φ x) :=
    (hf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have he : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ.eventually (by decide), hv.continuousAt.eventually (hf.eventually (by decide))] with y hy hz
    exact fderiv_comp y (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  rw [he.fderiv_eq]
  exact congrArg (fun B : Hess E => B v w)
    (((b.hasFDerivAt.comp x hv.hasFDerivAt).clm_comp a.hasFDerivAt).fderiv)

#print axioms hessian_pullback
end PolarVolumes.OpenPath
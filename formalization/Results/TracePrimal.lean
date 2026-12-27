import Results.TracePath
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace PolarVolumes.TraceRef
open Area Set Gap Transverse Transverse.Input Filter Topology
open scoped ContDiff
variable {K : Set Plane} {f g : Plane → ℝ} {p q : Plane → Plane} {t c : ℝ}

theorem smooth_inverse (U : Barrier K) : ContDiff ℝ ∞ U.q := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨e,he⟩ := U.equivalence x
  have d : HasFDerivAt U.g e.toContinuousLinearMap (U.q x) := by
    rw [he]
    exact ((U.smooth _ (U.mem x)).differentiableAt (by simp)).hasFDerivAt
  have h := U.smooth _ (U.mem x)
  have hq := h.to_localInverse d (by simp)
  have hg := (h.hasStrictFDerivAt d (by simp)).localInverse_unique (g := U.q) (by
    filter_upwards [isOpen_interior.mem_nhds (U.mem x)] with y hy
    exact U.left y hy)
  rw [U.right] at hq hg
  exact hq.congr_of_eventuallyEq hg

theorem smooth_primal (U : Barrier K) (A : Primal K f U.q) :
    ContDiff ℝ ∞ f := by
  refine contDiff_infty_iff_fderiv.mpr ⟨A.diff,?_⟩
  rw [show fderiv ℝ f = cotL ∘ U.q from funext fun x => (A.grad x).fderiv]
  exact cotL.contDiff.comp (smooth_inverse U)

theorem first_log (A : Primal K f p) (B : Primal K g q)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : First g p q t c) (x : Plane) :
    Real.log (determinant f x) = (1-t)*Real.log (determinant g x)
      - 3*t*(0*f x+(1-0)*g x)+(c+t*Real.log 9) := by
  have h := he x
  unfold ricci at h
  rw [Real.log_div (A.det_pos _).ne' (B.det_pos _).ne',
    Real.log_div (mul_pos (by norm_num) (Real.exp_pos _)).ne' (B.det_pos _).ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  rw [det_grad hf A.directional A.jac,det_grad hg B.directional B.jac]
  unfold jacobian at h
  linarith

theorem second_log (A : Primal K f p) (B : Primal K g q)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : Equation f g p q t c) (x : Plane) :
    Real.log (determinant f x) = (1-1)*Real.log (determinant g x)
      - 3*1*(t*f x+(1-t)*g x)+(c+Real.log 9) := by
  rw [det_grad hf A.directional A.jac,det_grad hg B.directional B.jac]
  change Real.log (jacobian p x) = _
  rw [deshift A B he,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
  unfold Sublevel.path
  ring

#print axioms smooth_inverse
#print axioms smooth_primal
#print axioms first_log
#print axioms second_log
end PolarVolumes.TraceRef
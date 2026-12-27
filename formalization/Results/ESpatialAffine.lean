import Results.ESpatialBump
import Results.ESpatialTransport
import Results.OpenPullback
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

def rankOne (r : ℝ) (h : E) := (r^2) • ContinuousLinearMap.toSpanSingleton ℝ h
def affineShift (r : ℝ) (h x : E) := r • x + rankOne r h (η x)

theorem affine_smooth (r : ℝ) (h : E) : ContDiff ℝ 2 (affineShift r h) :=
  (show ContDiff ℝ 2 (fun x : E => r • x) by fun_prop).add
    ((rankOne r h).contDiff.comp η.contDiff)

theorem affine_grad (r : ℝ) (h x : E) :
    fderiv ℝ (affineShift r h) x =
      r • ContinuousLinearMap.id ℝ E + (rankOne r h).comp (fderiv ℝ η x) := by
  have d : ContDiff ℝ 2 (η : E → ℝ) := η.contDiff
  exact (((hasFDerivAt_id (𝕜:=ℝ) x).const_smul r).add
    ((rankOne r h).hasFDerivAt.comp x (d.differentiable (by norm_num) x).hasFDerivAt)).fderiv

theorem affine_hess (r : ℝ) (h x v w : E) :
    fderiv ℝ (fderiv ℝ (affineShift r h)) x v w =
    (r^2 * fderiv ℝ (fderiv ℝ η) x v w) • h := by
  let F := (ContinuousLinearMap.compL ℝ E ℝ E) (rankOne r h)
  have hv : fderiv ℝ (affineShift r h) =
      fun y => r • ContinuousLinearMap.id ℝ E + F (fderiv ℝ η y) := funext (affine_grad r h)
  have d : ContDiff ℝ 2 (η : E → ℝ) := η.contDiff
  have D := (d.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x
  have d2 := ((F.hasFDerivAt.comp x D.hasFDerivAt).const_add (r • ContinuousLinearMap.id ℝ E)).fderiv
  simp only [Function.comp_apply] at d2
  rw [hv,d2]
  change (r^2) • (fderiv ℝ (fderiv ℝ η) x v w • h) = _
  rw [smul_smul]

def tilt (r : ℝ) (h x v : E) := v + r • (fderiv ℝ η x v • h)
theorem affine_apply (r : ℝ) (h x v : E) :
    fderiv ℝ (affineShift r h) x v = r • tilt r h x v := by
  rw [affine_grad]
  change r • v + (r^2) • (fderiv ℝ η x v • h) = r • (v + r • (fderiv ℝ η x v • h))
  rw [smul_add,pow_two,mul_smul]

theorem affine_first {r : ℝ} {h x : E} {u : E → ℝ}
    (hu : ContDiffAt ℝ 2 u (affineShift r h x)) (v : E) :
    fderiv ℝ (u ∘ affineShift r h) x v =
      r * fderiv ℝ u (affineShift r h x) (tilt r h x v) := by
  rw [fderiv_comp x (hu.differentiableAt (by norm_num))
    ((affine_smooth r h).differentiable (by norm_num) x),ContinuousLinearMap.comp_apply,affine_apply,map_smul]
  rfl

theorem affine_second {r : ℝ} {h x : E} {u : E → ℝ}
    (hu : ContDiffAt ℝ 2 u (affineShift r h x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ affineShift r h)) x v w =
      r^2 * fderiv ℝ (fderiv ℝ η) x v w * fderiv ℝ u (affineShift r h x) h +
      r^2 * fderiv ℝ (fderiv ℝ u) (affineShift r h x) (tilt r h x v) (tilt r h x w) := by
  rw [OpenPath.hessian_pullback (affine_smooth r h).contDiffAt hu,affine_hess,affine_apply,affine_apply]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring
#print axioms affine_second
end PolarVolumes.Spatial

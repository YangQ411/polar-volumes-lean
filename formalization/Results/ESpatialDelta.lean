import Results.ESpatialAffine
import Results.ESpatialLinear
import Results.ESpatialMotion
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

def triple (r : ℝ) (h x : E) (a b c : FullJet) : Input :=
  ((((r,h),a),(x,b)),invS r (c-b))

theorem triple_first {r : ℝ} (hr : r ≠ 0) (h x v : E) (b c : FullJet) (y : E) :
    let a := triple r h y (entries η x) b c
    (a.2 + correction a).2.1 v =
      r⁻¹ * (c.2.1 v - b.2.1 v) + c.2.1 h * fderiv ℝ η x v := by
  simp only [triple,correction,recover_phys hr]
  rfl

theorem triple_second {r : ℝ} (hr : r ≠ 0) (h x v w : E) (b c : FullJet) (y : E) :
    let a := triple r h y (entries η x) b c
    (a.2 + correction a).2.2 v w =
      (c.2.2 v w - b.2.2 v w) + (c.2.1 h * fderiv ℝ (fderiv ℝ η) x v w +
        (c.2.2 (tilt r h x v) (tilt r h x w) - c.2.2 v w)) := by
  simp only [triple,correction,recover_phys hr]
  rfl

theorem geom_delta {r : ℝ} (hr : r ≠ 0) {h x : E} {u : E → ℝ}
    (hu : ContDiffAt ℝ 2 u (affineShift r h x)) (hv : ContDiffAt ℝ 2 u (affineShift r 0 x)) :
    let a := triple r h (affineShift r 0 x) (entries η x)
      (entries u (affineShift r 0 x)) (entries u (affineShift r h x))
    (r⁻¹ ^ 2) • (entries (u ∘ affineShift r h) x - entries (u ∘ affineShift r 0) x) =
      a.2 + correction a := by
  intro a
  refine Prod.ext ?_ (Prod.ext (ContinuousLinearMap.ext fun v => ?_)
    (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_))
  · change r⁻¹ ^ 2 * (u (affineShift r h x) - u (affineShift r 0 x)) =
      r⁻¹ ^ 2 * (u (affineShift r h x) - u (affineShift r 0 x)) + 0
    rw [add_zero]
  · refine Eq.trans ?_ (triple_first hr h x v (entries u (affineShift r 0 x)) (entries u (affineShift r h x)) (affineShift r 0 x)).symm
    change r⁻¹ ^ 2 * (fderiv ℝ (u ∘ affineShift r h) x v - fderiv ℝ (u ∘ affineShift r 0) x v) = _
    rw [affine_first hu,affine_first hv]
    simp only [entries,tilt,map_add,map_smul,smul_eq_mul,map_zero,mul_zero,add_zero]
    field_simp
    ring
  refine Eq.trans ?_ (triple_second hr h x v w (entries u (affineShift r 0 x)) (entries u (affineShift r h x)) (affineShift r 0 x)).symm
  change r⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ (u ∘ affineShift r h)) x v w -
    fderiv ℝ (fderiv ℝ (u ∘ affineShift r 0)) x v w) = _
  rw [affine_second hu,affine_second hv]
  have z (v : E) : tilt r 0 x v = v := by simp [tilt]
  simp only [entries,z,map_zero,mul_zero,zero_add]
  field_simp
  ring
#print axioms geom_delta
end PolarVolumes.Spatial

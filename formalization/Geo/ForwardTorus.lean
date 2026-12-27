import Geo.VolumeTorus
import Fwd.Dictionary
import BPeriod
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3000

def radiansEquiv : Reduction.T ≃ₜ P2B.T :=
  Homeomorph.piCongrRight fun _ => AddCircle.homeomorphCircle one_ne_zero

@[simp] theorem radiansEquiv_apply (t : Reduction.T) (i : Fin 3) :
    radiansEquiv t i = AddCircle.toCircle (t i) := by
  exact AddCircle.homeomorphCircle_apply one_ne_zero _

theorem radiansEquiv_add (s t : Reduction.T) :
    radiansEquiv (s+t) = radiansEquiv s * radiansEquiv t := by
  funext i
  simp [AddCircle.toCircle_add]

theorem radiansEquiv_zero : radiansEquiv 0 = 1 := by
  funext i
  simp

theorem symm_mul (s t : P2B.T) :
    radiansEquiv.symm (s*t) = radiansEquiv.symm s + radiansEquiv.symm t := by
  apply radiansEquiv.injective
  rw [radiansEquiv_add]
  simp

theorem symm_one : radiansEquiv.symm 1 = 0 := by
  apply radiansEquiv.injective
  rw [radiansEquiv_zero]
  simp

theorem radiansEquiv_orbit (u : ConeHessian.Space) (t : ℝ) :
    radiansEquiv (radians (t • u)) = P2B.orbit u t := by
  funext i
  rw [radiansEquiv_apply]
  change AddCircle.toCircle ((1/(2*π) * (t * u i) : ℝ) : UnitAddCircle) = Circle.exp (t * u i)
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

theorem symm_orbit (u : ConeHessian.Space) (t : ℝ) :
    radiansEquiv.symm (P2B.orbit u t) = radians (t • u) := by
  rw [← radiansEquiv_orbit,Homeomorph.symm_apply_apply]

theorem periods (u : ConeHessian.Space) (t : ℝ) :
    P2B.orbit u t = 1 ↔ ∀ i, ∃ k : ℤ, t * u i = 2*π*k := by
  rw [← radiansEquiv_orbit,← radiansEquiv_zero,radiansEquiv.injective.eq_iff,radians_period]
  rfl

end Geo.Forward
#print axioms Geo.Forward.radiansEquiv_orbit
#print axioms Geo.Forward.periods


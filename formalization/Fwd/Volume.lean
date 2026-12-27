import Fwd.Metric

noncomputable section
namespace Fwd
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Area Transverse
open ConeHessian Dynamics Moment Comparison Analytic.Patch
open Sharp RoundTwo.Gen Realization
open scoped ENNReal ContDiff Manifold Real Topology Classical IntermediateField
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 65000
set_option synthInstance.maxHeartbeats 900000

variable {m : ℕ} {s : Param m ℤ} {z : Plane}
    {S : Solution (interior (body (ray s) z))}
    (hs : Strict (Sharp.point s))
    (c : ChartConclusion (ray s) z S) (hp : ReebSlice.positive (ray s) (direction z))

theorem volume (hw : Sharp.Witness (m+3) (hull (Sharp.point s)) z)
    (ν : Measure (Section.level c.choose)) (hg : RiemannianMeasure c (covered hs) hp ν) :
    (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (Sharp.point s)) z / 27 := by
  have hn := neutral c (covered hs) hp (patch hs (iC m)) (asFan hs) (dualEq hs)
    hw.2.2.1.1 (latticeFG s)
  exact (hn.2.2.2 ν (riemannian_isLevelVolume c (covered hs) hp hg)).2.2.2

#check volume
#print axioms volume
end Fwd

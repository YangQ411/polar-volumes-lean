import Fwd.Identify
import Fwd.FanLevel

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

/-- Specify the same geometric object without putting a numerical value into its definition. -/
def intrinsicLevel (ν : Measure (Section.level c.choose)) : Prop :=
  letI := Section.levelSpace (Section.potential_data (covered hs) c) hp (covered hs)
  LinkMetric (dd c (covered hs) hp) (gg c (covered hs) hp)
    (xx c (covered hs) hp) (ee c (covered hs) hp) (aa c) (direction z) ν

theorem realize (m : ℕ) :
    ∃ (s : Param m ℤ) (z : Plane) (hs : Strict (Sharp.point s)),
      Sharp.Witness (m+3) (hull (Sharp.point s)) z ∧
      ∃ (S : Solution (interior (body (ray s) z))) (c : ChartConclusion (ray s) z S)
        (hp : ReebSlice.positive (ray s) (direction z)) (ν : Measure (Section.level c.choose)),
        intrinsicLevel hs c hp ν ∧
        GeometricMinimum c (covered hs) hp ∧
        P2Link.betti ↥(Section.level c.choose) m ∧ SimplyConnectedSpace ↥(Section.level c.choose) ∧
        MetricVolumeLaw c (covered hs) hp ν := by
  obtain ⟨s,z,hs,hw,_⟩ := selected m
  let _ := linkChart hs
  let _ := coneChart hs
  obtain ⟨S,c,hp,se,_,_,hgm,hsc,hb,ν,hν,he,_⟩ := fullLevel hs hw
  exact ⟨s,z,hs,hw,S,c,hp,ν,Realization.identify c (covered hs) hp (equivariant hs)
    se ν hν he.1.2.2.1,hgm,hb,hsc,he.1⟩

#check intrinsicLevel
#print axioms intrinsicLevel
#check realize
#print axioms realize
end Fwd

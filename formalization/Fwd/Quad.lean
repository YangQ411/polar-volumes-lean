import Fwd.Identify
import Fwd.QuadTopology

noncomputable section
namespace Fwd
open P2Q PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open LinkIntegral MeasureTheory Set Comparison
open scoped Real IntermediateField
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 60000
set_option synthInstance.maxHeartbeats 950000

theorem quadIntrinsic :
    letI := atlasQ
    SimplyConnectedSpace L ∧ P2Link.betti L 1 ∧
    ∃ ν : Measure L, LinkMetric DQ gQ xiQ etaQ actQ (direction chosenCenter) ν ∧
      (ν univ).toReal / π^3 = (46 + 13 * Real.sqrt 13) / 324 ∧
      IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
      Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2 := by
  let _ := atlasQ
  obtain ⟨ν,hν,_⟩ := sphereRatio.2.2
  obtain ⟨law,_,_,sphere,_,_,_,_,_,ratio,_,_,hi,hd⟩ := hν
  unfold MetricRatio at ratio hi hd
  rw [sphere] at ratio hi hd
  exact ⟨quadTopology.2.2.2.2.1,quadTopology.2.2.2.2.2,ν,
    Realization.identify chartData covered positive PolarVolumes.Plus.Quadratic.equivariant
      sphereRatio.1 ν law.2.1 law.2.2.1,
    ratio.trans realized.1.2,hi.isAlgebraic,hd⟩

#check quadIntrinsic
#print axioms quadIntrinsic
end Fwd

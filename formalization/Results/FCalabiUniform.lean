import Results.FCompactEnergy
import Results.FCalabiScalar
import Results.FCalabiInterior
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

def Estimates (C : ℝ) (e : Fn U →+* ℂ) : Prop :=
  0 ≤ (e (energy m.G m.H m.Γ)).re ∧
  (∀ i j k, ‖e (m.Γ i j k)‖^2 ≤ C * (e (energy m.G m.H m.Γ)).re) ∧
  (e (energy m.G m.H m.Γ)).re ≤ C * (e (traceGain m.G m.H m.Γ)).re ∧
  |(e (lower m.G m.H m.P m.q m.Γ)).re| ≤ C * (1 + (e (energy m.G m.H m.Γ)).re)

theorem estimates_uniform (U : Patch) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Metric U, m.Bounds K → ∀ x : U.dom, m.Estimates C (ev x) := by
  obtain ⟨C,hC,h⟩ := energy_estimates K
  refine ⟨C,hC,?_⟩
  intro m hm x
  obtain ⟨hg,hh,hg',hh',hp,hq⟩ := hm x
  have hi : atM x m.G * atM x m.H = 1 := by
    rw [← at_mul,m.gh]
    exact map_one ((ev x).mapMatrix)
  unfold Estimates
  rw [energy,at_pair,at_gain,at_lower]
  exact h _ _ (atM x m.P) (atF x m.q) (atF x m.Γ) hg hh hi hg' hh' hp hq

end Metric
end PolarVolumes.LocalLift.Calabi

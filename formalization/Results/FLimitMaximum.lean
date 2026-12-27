import Results.FCalabiBounds
import Results.FCalabiStar
import Results.FLimitGram
import Results.FLimitRotated
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 420000

variable {U : Patch}


/-- Test the inverse metric against the real Hessian in each complex
direction. Positivity of the dual metric suffices for the contraction. -/
theorem max_L (m : Metric U) (x : U.dom) (hh : (atM x m.H).PosDef)
    (s : Fn U) (hs : star s = s)
    (hm : IsLocalMax (fun z => (fn s z).re) (x:Z4)) :
    (ev x (m.L s)).re ≤ 0 := by
  have ht := contract_nonpos (atM x m.H) (fun i j => ev x (D i (B j s))) hh
    (hol_nonpos x s hm)
  simp only [Metric.L,map_sum,map_mul]
  exact ht

#print axioms max_L
end PolarVolumes.LocalLift.Calabi

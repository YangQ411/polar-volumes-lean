import Results.FCalabiMatrix
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}


def atM (x : U.dom) (A : Mat U) := (ev x).mapMatrix A

namespace Metric
variable (m : Metric U)

def Bounds (K : ℝ) : Prop :=
  ∀ x : U.dom, (atM x m.G).PosDef ∧ (atM x m.H).PosDef ∧
    (∀ i j, ‖ev x (m.G i j)‖ ≤ K) ∧ (∀ i j, ‖ev x (m.H i j)‖ ≤ K) ∧
    (∀ i j, ‖ev x (m.P i j)‖ ≤ K) ∧ (∀ i j k, ‖ev x (D i (m.P j k))‖ ≤ K)

end Metric

def InteriorEstimate : Prop :=
  ∀ (U : Patch) (K : ℝ) (x : Z4), x ∈ U.dom →
    ∃ W ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ m : Metric U, m.Bounds K →
      ∀ y : U.dom, (y:Z4) ∈ W → ∀ i j k, ‖ev y (m.Γ i j k)‖ ≤ C

end PolarVolumes.LocalLift.Calabi

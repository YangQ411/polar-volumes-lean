import Results.FCalabiBounds
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

/-- Uniform comparison with control on P and on the *fixed* contribution
P + a G and its derivative. The coefficient a is 3t. -/
def BoundsII (K a : ℝ) : Prop :=
  |a| ≤ 3 ∧ ∀ x : U.dom, (atM x m.G).PosDef ∧ (atM x m.H).PosDef ∧
    (∀ i j, ‖ev x (m.G i j)‖ ≤ K) ∧ (∀ i j, ‖ev x (m.H i j)‖ ≤ K) ∧
    (∀ i j, ‖ev x (m.P i j)‖ ≤ K) ∧
    (∀ i j, ‖ev x (m.P i j + cn (a:ℂ) * m.G i j)‖ ≤ K) ∧
    (∀ i j k, ‖ev x (D i (m.P j k + cn (a:ℂ) * m.G j k))‖ ≤ K)

end Metric

def InteriorEstimateII : Prop :=
  ∀ (U : Patch) (K : ℝ) (x : Z4), x ∈ U.dom →
    ∃ W ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ (m : Metric U) (a : ℝ), m.BoundsII K a →
      ∀ y : U.dom, (y:Z4) ∈ W → ∀ i j k, ‖ev y (m.Γ i j k)‖ ≤ C

theorem absorb_error (C e s a : ℝ) (_hc : 0 < C) (hs : 0 ≤ s) (ha : |a| ≤ 3)
    (he : |e| ≤ C * (1 + s)) :
    |e + a * s| ≤ (C + 3) * (1 + s) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hs]
  linarith only [he,mul_le_mul_of_nonneg_right ha hs]

theorem relax_gain (C s g : ℝ) (hc : 0 < C) (hs : 0 ≤ s) (hg : s ≤ C*g) :
    s ≤ (C + 3)*g := by
  have h : 0 ≤ g := nonneg_of_mul_nonneg_right (hs.trans hg) hc
  linarith

end PolarVolumes.LocalLift.Calabi

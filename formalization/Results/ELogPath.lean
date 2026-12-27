import Results.EPathBranch
import Results.EBanachLog
noncomputable section
namespace PolarVolumes.Lifted
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxSize 14000
set_option maxHeartbeats 700000

variable {X K V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ} {p : K → V}

def ratioLog (L : X →L[ℝ] X0 w p) (Q : QuadraticMap X (X0 w p)) (u : X) :=
  logOne (L u + Q u u)

theorem ratio_data (L : X →L[ℝ] X0 w p) (Q : QuadraticMap X (X0 w p)) :
    ratioLog L Q 0 = 0 ∧
    (∀ᶠ u in 𝓝 (0:X), ContDiffAt ℝ ∞ (ratioLog L Q) u) ∧
    HasFDerivAt (ratioLog L Q) L 0 := by
  refine ⟨?_,(OpenPath.smooth_log L Q).mono fun _ he => he.1,?_⟩
  · unfold ratioLog
    rw [map_zero,map_zero,add_zero,log_zero]
  · exact HasStrictFDerivAt.hasFDerivAt (OpenPath.strict_log L Q)

theorem small_segments {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : Y → Prop} (h : ∀ᶠ x in 𝓝 (0:Y), P x) :
    ∀ᶠ x in 𝓝 (0:Y), ∀ s ∈ Icc (0:ℝ) 1, P (s • x) := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:Y) hε] with x hx s hs
  apply he
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
    (by simpa [Metric.mem_ball] using hx)

#print axioms ratio_data
#print axioms small_segments
end PolarVolumes.Lifted

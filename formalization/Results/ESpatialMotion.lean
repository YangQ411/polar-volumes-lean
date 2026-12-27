import Results.ESpatialBump
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

def shift (r : ℝ) (h x : E) := r • clip x + (r^2*η x) • h

theorem shift_zero (r : ℝ) (x : E) : shift r 0 x = r • clip x := by simp [shift]
theorem shift_center (r : ℝ) (h : E) : shift r h 0 = r^2 • h := by
  simp [shift,clip,η_zero]

theorem motion {B : Set E} (hB : B ∈ 𝓝 (0:E)) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
    (∀ r : ℝ, ∀ x : E, dist (shift r 0 x) 0 ≤ ‖r‖ * A) ∧
    (∀ r : ℝ, ∀ h x : E, dist (shift r h x) (shift r 0 x) ≤ (‖r‖^2*C)*‖h‖) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : E, ‖h‖ ≤ 1 → ContractingInto B (shift r h) := by
  obtain ⟨A,hA,a,d⟩ := clip_control
  obtain ⟨C,hC,c,e⟩ := η_control
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨A,C,hA,hC,?_,?_,?_⟩
  · intro r x
    rw [shift_zero,dist_zero_right,norm_smul]
    exact mul_le_mul_of_nonneg_left (a x) (norm_nonneg _)
  · intro r h x
    rw [shift_zero,shift,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c x) (by positivity)) (norm_nonneg _)
  have ht : Tendsto (fun r : ℝ => ‖r‖*A+‖r‖^2*C) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => ‖r‖*A+‖r‖^2*C) 0 := by fun_prop
    simpa using (h.continuousWithinAt (s:=Set.Ioi 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds he),ht.eventually (gt_mem_nhds zero_lt_one)] with r hr hr' h hh
  refine ⟨?_,?_⟩
  · intro x
    apply hε
    rw [mem_ball,dist_zero_right,shift]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hr
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (a x) (norm_nonneg _)
    · rw [norm_smul,norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (by positivity) hh).trans (mul_le_mul_of_nonneg_left (c x) (by positivity))
  intro x y
  specialize d x y
  specialize e x y
  rw [Real.rpow_one] at d e
  rw [dist_eq_norm (shift r h x),shift,shift,add_sub_add_comm,← smul_sub,← sub_smul,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_mul,norm_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_left d (norm_nonneg r))
    ((mul_le_of_le_one_right (by positivity) hh).trans (mul_le_mul_of_nonneg_left e (by positivity)))).trans ?_
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_of_le_one_left dist_nonneg hr'.le
#print axioms motion
end PolarVolumes.Spatial

import Results.NewtonLaplacian
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

lemma scaled_outer_agrees (r : ℝ) (hr : 0 < r) {x : E} (hx : 1 < ‖r • x‖) :
    (fun y : E => r^2 • outer (r • y)) =ᶠ[𝓝 x] kernel := by
  filter_upwards [((stretch r).continuous.norm.tendsto x).eventually (Ioi_mem_nhds hx)] with y hy
  have h : 1 < ‖r • y‖ := hy
  rw [outer,psi_agrees (one_le_pow₀ h.le),smul_eq_mul]
  exact kernel_scale r hr y

lemma derivative_scale (r : ℝ) (hr : 0 < r) {x : E} (hx : 1 < ‖r • x‖) :
    fderiv ℝ kernel x = r^3 • fderiv ℝ outer (r • x) ∧
    fderiv ℝ (fderiv ℝ kernel) x = r^4 • fderiv ℝ (fderiv ℝ outer) (r • x) := by
  have h := scaled_outer_agrees r hr hx
  have hd := scale_D outer (outer_smooth.differentiable (by simp)) r 2
  refine ⟨h.fderiv_eq.symm.trans (hd x),?_⟩
  rw [← (h.fderiv (𝕜:=ℝ)).fderiv_eq,funext hd]
  have hs : ContDiff ℝ ∞ (fderiv ℝ outer) := outer_smooth.fderiv_right (by simp)
  exact scale_D _ (hs.differentiable (by simp)) r 3 x

lemma norm_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (r : ℝ) (hr : 0 < r) (k : ℕ) {b : ℝ} (hb : ‖v‖ ≤ b) : ‖r^k • v‖ ≤ r^k * b := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem derivative_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ kernel x‖ ≤ 8 * B / ‖x‖^3 ∧ ‖fderiv ℝ (fderiv ℝ kernel) x‖ ≤ 16 * B / ‖x‖^4 := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ outer) := outer_smooth.fderiv_right (by simp)
  have hc := hs.continuous.norm.add (hs.continuous_fderiv (by simp)).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) 2).bddAbove_image hc.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  have hp := norm_pos_iff.mpr hx
  let r := 2 / ‖x‖
  have hr : 0 < r := by unfold r; positivity
  have hy : ‖r • x‖ = 2 := by rw [norm_smul,Real.norm_of_nonneg hr.le,div_mul_cancel₀ _ hp.ne']
  have hm : r • x ∈ closedBall (0:E) 2 := by rw [mem_closedBall,dist_zero_right,hy]
  have hb : ‖fderiv ℝ outer (r • x)‖ + ‖fderiv ℝ (fderiv ℝ outer) (r • x)‖ ≤ max 1 B :=
    (hB (mem_image_of_mem _ hm)).trans (le_max_right _ _)
  obtain ⟨h₁,h₂⟩ := derivative_scale r hr (show 1 < ‖r • x‖ by rw [hy]; norm_num)
  rw [h₁,h₂]
  have ha : ‖fderiv ℝ outer (r • x)‖ ≤ max 1 B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ outer) (r • x)))).trans hb
  have hc' : ‖fderiv ℝ (fderiv ℝ outer) (r • x)‖ ≤ max 1 B :=
    (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ outer (r • x)))).trans hb
  constructor
  · refine (norm_bound (fderiv ℝ outer (r • x)) r hr 3 ha).trans_eq ?_
    unfold r
    ring
  · refine (norm_bound (fderiv ℝ (fderiv ℝ outer) (r • x)) r hr 4 hc').trans_eq ?_
    unfold r
    ring

#print axioms derivative_bounds
end PolarVolumes.Schauder.Newton
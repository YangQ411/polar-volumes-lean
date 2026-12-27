import Results.NewtonIntegral
import Results.NewtonRadial
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

theorem outer_formula (j : ℕ) (x : E) :
    dilate outer j x = (1 - scalarCut (‖((2:ℝ)^j) • x‖^2)) * kernel x := by
  rw [dilate,outer,psi,← mul_assoc,mul_comm _ (1 - _),mul_assoc]
  exact congrArg (fun a => (1 - scalarCut (‖((2:ℝ)^j) • x‖^2))*a)
    (kernel_scale ((2:ℝ)^j) (by positivity) x)

theorem outer_stabilizes (x : E) : ∀ᶠ j : ℕ in atTop, dilate outer j x = kernel x := by
  by_cases hx : x = 0
  · filter_upwards with j
    simp [outer_formula,hx,kernel]
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (‖x‖⁻¹))] with j hj
  have hn : 1 ≤ ‖((2:ℝ)^j) • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_le_iff₀ (norm_pos_iff.mpr hx),one_div]
    exact hj
  have he : scalarCut (‖((2:ℝ)^j) • x‖^2) = 0 := by
    apply scalarCut.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact one_le_pow₀ hn
  rw [outer_formula,he,sub_zero,one_mul]

theorem outer_limit {g : E → ℝ} (hg : Continuous g) (hk : HasCompactSupport g) :
    Tendsto (fun j : ℕ => ∫ x, dilate outer j x * g x) atTop (𝓝 (∫ x, kernel x * g x)) := by
  have hi : Integrable (fun x => kernel x * g x) :=
    kernel_local.integrable_smul_right_of_hasCompactSupport hg hk
  refine tendsto_integral_of_dominated_convergence (fun x => ‖kernel x * g x‖) ?_ hi.norm ?_ ?_
  · intro j
    have hc : Continuous outer := psi_smooth.continuous.comp (continuous_norm.pow 2)
    exact ((continuous_const.mul (hc.comp (stretch ((2:ℝ)^j)).continuous)).mul hg).aestronglyMeasurable
  · intro j
    filter_upwards with x
    rw [outer_formula,mul_assoc,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr scalarCut.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ scalarCut.nonneg)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [outer_stabilizes x] with j hj
    rw [hj]

#print axioms outer_limit
end PolarVolumes.Schauder.Newton
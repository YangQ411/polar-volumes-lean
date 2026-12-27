import Results.NewtonProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem kernel_local : LocallyIntegrable kernel volume := by
  have hd : Module.finrank ℝ E = 4 := by simp [E]
  refine locallyIntegrable_of_norm_le_rpow (C:=(4 * Real.pi^2)⁻¹) (α:=2)
    (by rw [hd]; norm_num) (by rw [hd]; norm_num) ?_ ?_
  · filter_upwards with x
    rw [kernel,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_nonneg (by positivity),
      Real.rpow_neg (norm_nonneg _), Real.rpow_two,one_div,mul_inv]
  · apply Measurable.aestronglyMeasurable
    unfold kernel
    fun_prop

theorem part_integral (j : ℕ) (x : E) :
    (∫ z, |part j (x-z)|) = ((4:ℝ)⁻¹)^j * ∫ z, |profile z| := by
  rw [integral_sub_left_eq_self (fun a => |part j a|) volume]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun a => |profile a|) ((2:ℝ)^j) (hR:=by positivity)
  simp only [part,dilate,abs_mul,abs_of_nonneg (sq_nonneg ((2:ℝ)^j))]
  rw [integral_const_mul,h,smul_eq_mul,show Module.finrank ℝ E = 4 by simp [E],← mul_assoc]
  rw [show (4:ℝ) = 2^2 by norm_num, inv_pow,← pow_mul 2 2 j,mul_comm 2 j,pow_mul]
  field_simp

theorem summable_part (x : E) :
    Summable (fun j => ∫ z, |part j (x-z)|) := by
  simp_rw [part_integral]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by norm_num)).mul_right _

def localized (f : E → ℝ) (x : E) := ∫ z, f z * (cut (x-z) * kernel (x-z))

theorem convolution_eq (f : E → ℝ) {M : ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ M) (x : E) :
    (∑' n, ∫ z, f z * part n (x-z)) = localized f x := by
  have hi (j) : Integrable (fun z => part j (x-z)) :=
    ((part_smooth j).continuous.integrable_of_hasCompactSupport (part_compact j)).comp_sub_left x
  have h (j) : Integrable (fun z => f z * part j (x-z)) := by
    refine ((hi j).abs.const_mul M).mono' (hf.aestronglyMeasurable.mul (hi j).1) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  have hs : Summable (fun n => ∫ z, ‖f z * part n (x-z)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      ?_ ((summable_part x).mul_left M)
    intro n
    rw [← integral_const_mul]
    refine integral_mono (h n).norm ((hi n).abs.const_mul M) ?_
    intro z
    dsimp only
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  rw [integral_tsum_of_summable_integral_norm h hs,localized]
  apply integral_congr_ae
  filter_upwards with z
  rw [tsum_mul_left,part_sum]

#print axioms kernel_local
#print axioms summable_part
#print axioms convolution_eq
end PolarVolumes.Schauder.Newton

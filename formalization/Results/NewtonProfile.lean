import Results.HolderConvolution
import Results.HolderShell
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 4)
def kernel (x : E) : ℝ := -1 / (4 * Real.pi^2 * ‖x‖^2)
def cut : ContDiffBump (0 : E) := ⟨1/2,1,by norm_num,by norm_num⟩
def profile (x : E) := (cut x - cut ((2:ℝ) • x)) * kernel x
def dilate (k : E → ℝ) (j : ℕ) (x : E) := ((2:ℝ)^j)^2 * k (((2:ℝ)^j) • x)
def part := dilate profile

theorem kernel_smooth {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ kernel x := by
  unfold kernel
  have h : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ hx
  exact contDiffAt_const.div (contDiffAt_const.mul (h.pow 2))
    (by have h' := norm_pos_iff.mpr hx; positivity)

theorem cut_off {x : E} (hx : 1 ≤ ‖x‖) : cut x = 0 := by
  have e : x ∉ Function.support (⇑cut) := by
    rw [cut.support_eq,mem_ball,dist_zero_right]
    exact not_lt.mpr hx
  exact not_ne_iff.mp e

theorem stretch (a : ℝ) : ContDiff ℝ ∞ (fun x : E => a • x) :=
  (a • (ContinuousLinearMap.id ℝ E)).contDiff

lemma zero_near : profile =ᶠ[𝓝 0] 0 := by
  have ht : Tendsto (fun x : E => (2:ℝ) • x) (𝓝 0) (𝓝 0) := by
    simpa using (stretch 2).continuous.tendsto 0
  filter_upwards [cut.eventuallyEq_one, cut.eventuallyEq_one.comp_tendsto ht] with x hx h2
  change cut x = 1 at hx
  change cut ((2:ℝ) • x) = 1 at h2
  simp [profile,hx,h2]

set_option maxHeartbeats 1000000 in
theorem profile_smooth : ContDiff ℝ ∞ profile := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq zero_near
  exact (cut.contDiff.contDiffAt.sub (cut.contDiff.comp
    (stretch 2)).contDiffAt).mul (kernel_smooth hx)

theorem profile_off {x : E} (hx : 1 ≤ ‖x‖) : profile x = 0 := by
  have h : 1 ≤ ‖(2:ℝ) • x‖ := by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith
  simp [profile,cut_off hx,cut_off h]

theorem profile_support : tsupport profile ⊆ closedBall (0:E) 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (profile_off h.le)

theorem profile_compact : HasCompactSupport profile :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) profile_support

theorem kernel_scale (a : ℝ) (ha : 0 < a) (x : E) :
    a^2 * kernel (a • x) = kernel x := by
  rw [kernel,kernel,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
  by_cases hx : x = 0
  · simp [hx]
  have h := norm_pos_iff.mpr hx
  field_simp

theorem part_eq (j : ℕ) (x : E) :
    part j x = cut (((2:ℝ)^j) • x) * kernel x -
      cut (((2:ℝ)^(j+1)) • x) * kernel x := by
  unfold part dilate profile
  rw [← mul_assoc, mul_comm _ (cut _ - _), mul_assoc,kernel_scale _ (by positivity),
    ← mul_smul,← pow_succ',sub_mul]

theorem part_smooth (j : ℕ) : ContDiff ℝ ∞ (part j) :=
  contDiff_const.mul (profile_smooth.comp (stretch ((2:ℝ)^j)))

theorem part_compact (j : ℕ) : HasCompactSupport (part j) := by
  refine (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  apply le_of_not_gt
  intro h
  have hn : 1 ≤ ‖((2:ℝ)^j) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h.le
  exact hx (by simp [part,dilate,profile_off hn])

theorem part_sum (x : E) : ∑' n, part n x = cut x * kernel x := by
  by_cases hx : x = 0
  · simp [hx,part,dilate,profile,kernel]
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (‖x‖⁻¹))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  have hcut (n) (h : N ≤ n) : cut (((2:ℝ)^n) • x) = 0 := by
    apply cut_off
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_le_iff₀ (norm_pos_iff.mpr hx),one_div]
    exact hN n h
  rw [tsum_eq_sum (s:=Finset.range N) (fun n hn => by
    have h : N ≤ n := le_of_not_gt (by simpa using hn)
    rw [part_eq,hcut n h,hcut (n+1) (by omega),zero_mul,sub_zero])]
  simp_rw [part_eq]
  rw [Finset.sum_range_sub' (fun n => cut (((2:ℝ)^n) • x)*kernel x), hcut N le_rfl]
  simp

#print axioms kernel_smooth
#print axioms part_sum
#print axioms profile_compact
#print axioms part_smooth
#print axioms part_compact
end PolarVolumes.Schauder.Newton

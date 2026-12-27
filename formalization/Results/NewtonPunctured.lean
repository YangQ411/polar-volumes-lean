import Results.NewtonDiagonal
import Results.NewtonLimit
import Results.DistributionTests
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

def coreBall (j : ℕ) := closedBall (0:E) (((2:ℝ)^j)⁻¹)

theorem core_mem (j : ℕ) (x : E) : x ∈ coreBall j ↔
    ((2:ℝ)^j) • x ∈ closedBall (0:E) 1 := by
  rw [coreBall,mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,
    norm_smul,Real.norm_of_nonneg (by positivity),← one_div,le_div_iff₀ (by positivity),mul_comm]

theorem away_eq (j : ℕ) {x : E} (hx : x ∉ coreBall j) :
    fderiv ℝ (fderiv ℝ (dilate outer j)) x = fderiv ℝ (fderiv ℝ kernel) x := by
  have he : dilate outer j =ᶠ[𝓝 x] kernel := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∈ (coreBall j)ᶜ from hx)] with y hy
    have hn : 1 < ‖((2:ℝ)^j) • y‖ := by
      have h : y ∉ coreBall j := hy
      rw [core_mem,mem_closedBall,dist_zero_right] at h
      exact lt_of_not_ge h
    have hz : scalarCut (‖((2:ℝ)^j) • y‖^2) = 0 := by
      apply scalarCut.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact one_le_pow₀ hn.le
    rw [outer_formula,hz,sub_zero,one_mul]
  exact (he.fderiv (𝕜:=ℝ)).fderiv_eq

theorem in_core (v x : E) (j : ℕ) :
    ((2:ℝ)^j)^4 * diagonalCore v (((2:ℝ)^j) • x) =
      (coreBall j).indicator (fun y => dirD v (dirD v (dilate outer j)) y) x := by
  by_cases hx : x ∈ coreBall j
  · let r := (2:ℝ)^j
    have hs : ContDiff ℝ ∞ (fderiv ℝ outer) := outer_smooth.fderiv_right (by simp)
    have h (y : E) : fderiv ℝ (dilate outer j) y = r^3 • fderiv ℝ outer (r • y) :=
      scale_D outer (outer_smooth.differentiable (by simp)) r 2 y
    rw [diagonalCore,indicator_of_mem ((core_mem j x).mp hx),indicator_of_mem hx,
      twice_eq (scaled_smooth j),funext h,scale_D _ (hs.differentiable (by simp)) r 3 x]
    rfl
  simp [diagonalCore,indicator_of_notMem hx, indicator_of_notMem (mt (core_mem j x).mpr hx)]

theorem punctured_eq (v : E) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (j : ℕ) :
    (∫ x in (coreBall j)ᶜ, fderiv ℝ (fderiv ℝ kernel) x v v * g x) =
      (∫ x, dilate outer j x * dirD v (dirD v g) x) -
      ∫ x, (((2:ℝ)^j)^4 * diagonalCore v (((2:ℝ)^j) • x)) * g x := by
  have hs := scaled_smooth j
  have hi : Integrable (fun x => dirD v (dirD v (dilate outer j)) x * g x) :=
    (dir_smooth (dir_smooth hs v) v).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hk
  have hm : MeasurableSet (coreBall j) := measurableSet_closedBall
  rw [one_ibp hs (dir_smooth hg v) (dir_compact hk v) v,one_ibp (dir_smooth hs v) hg hk v,neg_neg]
  simp_rw [in_core,← indicator_mul_left]
  rw [integral_indicator hm,← integral_add_compl hm hi,add_sub_cancel_left]
  apply setIntegral_congr_fun hm.compl
  intro x hx
  dsimp only
  rw [twice_eq hs,away_eq j (x:=x) hx]

theorem diagonal_distribution {v : E} (hv : ‖v‖ = 1) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Tendsto (fun j : ℕ => ∫ x in (coreBall j)ᶜ, fderiv ℝ (fderiv ℝ kernel) x v v * g x)
      atTop (𝓝 ((∫ x, kernel x * dirD v (dirD v g) x) - g 0 / 4)) := by
  simp_rw [punctured_eq v hg hk]
  exact (outer_limit (dir_smooth (dir_smooth hg v) v).continuous
    (dir_compact (dir_compact hk v) v)).sub (diagonal_concentration hv hg.continuous hk)

#print axioms diagonal_distribution
end PolarVolumes.Schauder.Newton
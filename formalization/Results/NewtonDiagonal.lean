import Results.NewtonLaplacian
import Results.DistributionMass
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

def diagonalCore (v : E) : E → ℝ :=
  (closedBall (0:E) 1).indicator (fun x => fderiv ℝ (fderiv ℝ outer) x v v)

theorem diagonal_integrable (v : E) : Integrable (diagonalCore v) := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ outer) := outer_smooth.fderiv_right (by simp)
  have h := hs.continuous_fderiv (by simp)
  have hc : Continuous (fun x => fderiv ℝ (fderiv ℝ outer) x v v) :=
    (h.clm_apply continuous_const).clm_apply continuous_const
  exact (integrable_indicator_iff measurableSet_closedBall).2
    (hc.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _))

theorem diagonal_sum (x : E) : ∑ i, diagonalCore (basis i) x = mass x := by
  by_cases hx : x ∈ closedBall (0:E) 1
  · simpa only [diagonalCore,indicator_of_mem hx] using outer_lap x
  have hn : 1 < ‖x‖ := by simpa [mem_closedBall] using hx
  simp [diagonalCore,indicator_of_notMem hx,mass_zero hn]

theorem diagonal_eq {v w : E} (h : ‖v‖ = ‖w‖) :
    (∫ x, diagonalCore v x) = ∫ x, diagonalCore w x := by
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (Submodule.span ℝ {v-w})ᗮ
  have he : R v = w := Submodule.reflection_sub h
  rw [← MeasureTheory.integral_comp R (diagonalCore w),← he]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ closedBall (0:E) 1
  · have hr : R x ∈ closedBall (0:E) 1 := by simpa [mem_closedBall] using hx
    simp only [diagonalCore,indicator_of_mem hx,indicator_of_mem hr,outer_second,
      R.inner_map_map,R.norm_map]
  have hr : R x ∉ closedBall (0:E) 1 := by simpa [mem_closedBall] using hx
  simp only [diagonalCore,indicator_of_notMem hx,indicator_of_notMem hr]

theorem diagonal_mass {v : E} (hv : ‖v‖ = 1) : (∫ x, diagonalCore v x) = 1/4 := by
  have h (i : Fin 4) : (∫ x, diagonalCore (basis i) x) = ∫ x, diagonalCore v x :=
    diagonal_eq ((basis.orthonormal.1 i).trans hv.symm)
  have hs := mass_total
  simp_rw [← diagonal_sum] at hs
  rw [integral_finsetSum _ (fun i _ => diagonal_integrable (basis i))] at hs
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num at hs
  linarith

theorem diagonal_concentration {v : E} (hv : ‖v‖ = 1)
    {g : E → ℝ} (hg : Continuous g) (hk : HasCompactSupport g) :
    Tendsto (fun j : ℕ => ∫ x, (((2:ℝ)^j)^4 * diagonalCore v (((2:ℝ)^j) • x)) * g x)
      atTop (𝓝 (g 0 / 4)) := by
  have hi := (diagonal_integrable v).const_mul 4
  have ht : (∫ x, 4 * diagonalCore v x) = 1 := by
    rw [integral_const_mul,diagonal_mass hv]
    norm_num
  have he := (concentrating hi ht hg hk).div_const 4
  apply he.congr'
  filter_upwards with j
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

#print axioms diagonal_mass
#print axioms diagonal_concentration
end PolarVolumes.Schauder.Newton
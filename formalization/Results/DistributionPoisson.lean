import Results.DistributionNewton
import Results.DistributionFubini
import Results.NewtonClassical
import Results.NewtonPotential
noncomputable section
namespace PolarVolumes.Schauder.Newton
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

theorem local_test {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hu : tsupport g ⊆ ball 0 (1/4)) {z : E} (hz : ‖z‖ ≤ 1/4) :
    (∫ x, shortKernel (x-z) * lap g x) = g z := by
  rw [← shifted_fundamental hg hc z]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport g
  · have hu' := hu hx
    rw [mem_ball,dist_zero_right] at hu'
    have hh : ‖x-z‖ ≤ 1/2 := by linarith [norm_sub_le x z]
    have h : cut (x-z) = 1 := cut.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right]; exact hh)
    rw [shortKernel,h,one_mul]
  · have he : lap g x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [twice_eq hg]
      have hh : x ∉ tsupport (fderiv ℝ g) := fun hh => hx (tsupport_fderiv_subset ℝ hh)
      rw [fderiv_of_notMem_tsupport ℝ hh]
      rfl
    simp [he]

theorem poisson_weak {f : E → ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ closedBall 0 (1/4)) (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hu : tsupport g ⊆ ball 0 (1/4)) :
    (∫ x, localized f x * lap g x) = ∫ x, f x * g x := by
  have hi : Integrable f := hf.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs)
  rw [swap_potential hf hi (lap_cont hg) (lap_compact hg hc)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport f
  · have hv := hs hz
    rw [mem_closedBall,dist_zero_right] at hv
    rw [local_test hg hc hu hv]
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem poisson {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ} {M : ℝ}, 0 ≤ M → Continuous f →
      Bound univ α M f → tsupport f ⊆ closedBall 0 (1/4) →
      Jet univ α (M * C) (localized f) ∧ EqOn (lap (localized f)) f (ball 0 (1/4)) := by
  obtain ⟨C,hC,h⟩ := localized_jet hα hα'
  refine ⟨C,hC,?_⟩
  intro f M hm hf hb hs
  have hj := h hm hf hb
  exact ⟨hj,classical_of_weak isOpen_ball hα hj hf (poisson_weak hf hs)⟩

#print axioms poisson
end PolarVolumes.Schauder.Newton

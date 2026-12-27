import Results.ESpatialLocalized
import Results.ESpatialLimitBranch
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton


theorem translated_witness {r β : ℝ} (hr : r ≠ 0) {h : E} {B : Set E}
    {P : E × FullJet → ℝ} {u : E → ℝ}
    (hu : ∀ y ∈ B, ContDiffAt ℝ 2 u y ∧ P (y,entries u y) = 0)
    (e : ∀ x, shift r h x ∈ B) (e0 : ∀ x, shift r 0 x ∈ B)
    {b p : SectionSpace β Params} {z : SectionSpace β FullJet}
    (hp : ∀ x, readAt b x + readAt p x = (((r,h),entries η x),(r • clip x,entries u (r • clip x))))
    (hz : ∀ x, readAt z x = invS r (entries u (shift r h x) - entries u (shift r 0 x))) :
    Witness (forcing P) correction b p z ∧
      u (r^2 • h) = u 0 + r^2 * (readAt z 0).1 := by
  let w := fun x => r⁻¹^2 * ((u ∘ shift r h) x - (u ∘ shift r 0) x)
  have d : ContDiff ℝ 2 (u ∘ shift r h) := contDiff_iff_contDiffAt.mpr
    fun x => (hu _ (e x)).1.comp _ (shift_smooth r h).contDiffAt
  have d0 : ContDiff ℝ 2 (u ∘ shift r 0) := contDiff_iff_contDiffAt.mpr
    fun x => (hu _ (e0 x)).1.comp _ (shift_smooth r 0).contDiffAt
  have hw : ContDiff ℝ 2 w := contDiff_const.mul (d.sub d0)
  constructor
  · refine ⟨w,hw,?_,?_⟩
    · suffices tsupport w ⊆ tsupport η from this.trans η_supp
      apply closure_mono
      intro x hx
      by_contra hn
      apply hx
      have v : η x = 0 := not_ne_iff.mp hn
      simp [w,shift,v]
    intro x
    have f : (readAt b x + readAt p x,readAt z x) =
        triple r h (shift r 0 x) (entries η x) (entries u (shift r 0 x)) (entries u (shift r h x)) := by
      rw [hp,hz,shift_zero]
      rfl
    have t : entries w x = readAt z x +
        correction (readAt b x + readAt p x,readAt z x) := by
      rw [f,hz]
      unfold w
      rw [entries_sub_scale d d0]
      exact shift_delta hr (hu _ (e x)).1 (hu _ (e0 x)).1
    refine ⟨t,?_⟩
    rw [← trace_entries hw x,t,forcing]
    have a : moved (readAt b x + readAt p x,readAt z x) = shift r h x := by rw [hp]; rfl
    have c : phys (readAt b x + readAt p x,readAt z x) = entries u (shift r h x) := by
      rw [f,triple,recover_phys hr]
    have g : (readAt b x + readAt p x).2 = (shift r 0 x,entries u (shift r 0 x)) := by
      rw [hp,shift_zero]
    dsimp only
    rw [a,c,g,(hu _ (e x)).2,(hu _ (e0 x)).2]
    ring
  rw [hz,shift_center,shift_center,smul_zero]
  change u _ = u 0 + r^2 * (r⁻¹ ^ 2 * (u (r^2 • h) - u 0))
  rw [inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hr),one_mul,add_sub_cancel]
#print axioms translated_witness
end PolarVolumes.Spatial

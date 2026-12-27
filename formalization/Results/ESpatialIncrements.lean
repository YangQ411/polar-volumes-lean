import Results.ESpatialMotion
import Results.ESpatialLinear
import Results.ESpatialSuper
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton


theorem increments {β α M : ℝ} {B : Set E} {J : E → FullJet}
    (hb : 0 < β) (ha : β < α) (hm : 0 ≤ M) (hB : B ∈ 𝓝 (0:E))
    (hf : ∀ x ∈ B, ∀ y ∈ B, ‖J x - J y‖ ≤ M * dist x y ^ α) :
    ∃ d : ℝ → SectionSpace β FullJet, Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, readAt (d r) x = J (r • clip x) - J 0) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), (∀ x, shift r 0 x ∈ B) ∧
        ∃ z : E → SectionSpace β FullJet, Tendsto z (𝓝 0) (𝓝 0) ∧
          ∀ᶠ h in 𝓝 (0:E), (∀ x, shift r h x ∈ B) ∧
            ∀ x, readAt (z h) x = invS r (J (shift r h x) - J (shift r 0 x)) := by
  obtain ⟨A,C,_,_,h1,h2,h3⟩ := motion hB
  have ht : Tendsto (fun r : ℝ => ‖r‖ * A) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => ‖r‖ * A) 0 := by fun_prop
    simpa using (h.continuousWithinAt (s:=Set.Ioi 0)).tendsto
  have h0 : ContractingInto B (fun _ => 0) :=
    ⟨fun _ => mem_of_mem_nhds hB, fun x y => by simp [dist_nonneg]⟩
  obtain ⟨d,hd,vd⟩ := difference_converges (p:=fun r => shift r 0) (q:=fun _ _ => 0)
    hb ha hm hf ht (h3.mono fun r hr => ⟨hr 0 (by simp),h0,h1 r⟩)
  refine ⟨d,hd,?_,?_⟩
  · simpa only [shift_zero] using vd
  filter_upwards [h3] with r hr
  have hv : Tendsto (fun h : E => ‖r‖^2*C*‖h‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero,id_eq] using (continuousAt_id (x:=(0:E))).norm.tendsto.const_mul (‖r‖^2*C)
  have h4 : ∀ᶠ h in 𝓝 (0:E), ContractingInto B (shift r h) := by
    filter_upwards [Metric.ball_mem_nhds (0:E) zero_lt_one] with h hh
    rw [mem_ball,dist_zero_right] at hh
    exact hr h hh.le
  have h5 := hr 0 (by simp)
  obtain ⟨z,hz,vz⟩ := difference_converges (p:=shift r) (q:=fun _ => shift r 0)
    hb ha hm hf hv (h4.mono fun h hh => ⟨hh,h5,h2 r h⟩)
  let T := substField (weight β) (invS_smooth r)
  have e0 : T 0 = 0 := by
    apply sections_ext
    intro x
    change invS r 0 = 0
    simp [invS,S]
  refine ⟨h5.1,T ∘ z,?_,?_⟩
  · exact e0 ▸ ((subst_cont (weight β) (invS_smooth r)).continuousAt.tendsto.comp hz)
  filter_upwards [h4,vz] with h h' v
  exact ⟨h'.1, fun x => congrArg (invS r) (v x)⟩
#print axioms increments
end PolarVolumes.Spatial

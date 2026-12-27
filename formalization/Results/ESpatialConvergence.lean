import Results.ESpatialPair
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {α β M : ℝ}

def ContractingInto (B : Set E) (p : E → E) :=
  (∀ x, p x ∈ B) ∧ (∀ x y, dist (p x) (p y) ≤ dist x y)

theorem difference_converges {A : Type} {l : Filter A} {B : Set E}
    {f : E → V} {p q : A → E → E} {δ : A → ℝ}
    (hb : 0 < β) (ha : β < α) (hm : 0 ≤ M)
    (hf : ∀ x ∈ B, ∀ y ∈ B, ‖f x - f y‖ ≤ M * dist x y ^ α)
    (ht : Tendsto δ l (𝓝 0)) (hc : ∀ᶠ a in l, ContractingInto B (p a) ∧
      ContractingInto B (q a) ∧ ∀ x, dist (p a x) (q a x) ≤ δ a) :
    ∃ Z : A → SectionSpace β V, Tendsto Z l (𝓝 0) ∧
      ∀ᶠ a in l, ∀ x, readAt (Z a) x = f (p a x) - f (q a x) := by
  let F := fun a x => f (p a x) - f (q a x)
  have ha' := hb.trans ha
  have h0 : Tendsto (fun a => M * δ a ^ α) l (𝓝 0) := by
    simpa [Real.zero_rpow ha'.ne'] using
      (ht.rpow_const (p:=α) (Or.inr ha'.le)).const_mul M
  have hsup (ε : ℝ) (he : 0 < ε) : ∀ᶠ a in l, ∀ x, ‖F a x‖ ≤ ε := by
    filter_upwards [hc,h0.eventually (gt_mem_nhds he)] with a h hε x
    exact (hf _ (h.1.1 x) _ (h.2.1.1 x)).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (h.2.2 x) ha'.le) hm).trans hε.le)
  have hd : ∀ᶠ a in l, Held α (1+2*M) (F a) := by
    filter_upwards [hc,hsup 1 zero_lt_one] with a h h1
    refine ⟨fun x => (h1 x).trans (by linarith),?_⟩
    intro x y
    have h2 {g} (hg : ContractingInto B g) : ‖f (g x) - f (g y)‖ ≤ M * dist x y ^ α :=
      (hf _ (hg.1 x) _ (hg.1 y)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hg.2 x y) ha'.le) hm)
    unfold F
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (h2 h.1) (h2 h.2.1)).trans
      (by linarith [show 0 ≤ dist x y ^ α by positivity]))
  obtain ⟨t,e⟩ := interpolate hb ha (by positivity) hd hsup
  exact ⟨_,t,e.mono fun _ h x => h ⟨x⟩⟩

#print axioms difference_converges
end PolarVolumes.Spatial

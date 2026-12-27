import Results.PerturbSource
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000

open Schauder Schauder.Newton
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {α β M : ℝ}

def Held (α M : ℝ) (f : E → V) :=
  (∀ x, ‖f x‖ ≤ M) ∧ ∀ x y, ‖f x-f y‖ ≤ M * dist x y ^ α

abbrev SectionSpace (α : ℝ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Field (weight α) V

theorem lower_exp (hb : 0 < β) (ha : β < α) (hm : 0 ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : E → V, Held α M f → (∀ x, ‖f x‖ ≤ δ) → Held β ε f := by
  have h0 : Tendsto (fun s : ℝ => M * dist s 0 ^ (α-β)) (𝓝 0) (𝓝 0) := by
    have a : Tendsto (fun s : ℝ => dist s 0) (𝓝 0) (𝓝 0) :=
      by simpa using (continuous_id.dist (continuous_const (y:=(0:ℝ)))).tendsto 0
    simpa using (a.rpow_const_nhds_zero (sub_pos.mpr ha)).const_mul M
  obtain ⟨s,hp,hs⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)).and
    ((h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds he))).exists
  have hs' : M * s ^ (α-β) < ε := by
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_pos (show 0 < s from hp)] using hs
  let δ := min ε (ε * s ^ β / 2)
  have hpos : 0 < s := hp
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro f hf hf'
  refine ⟨fun x => (hf' x).trans (min_le_left _ _),?_⟩
  intro x y
  by_cases heq : x = y
  · subst x
    rw [sub_self,norm_zero]
    positivity
  rcases le_total (dist x y) s with h|h
  · apply (hf.2 x y).trans
    have e : M * dist x y ^ (α-β) ≤ ε :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg h (sub_nonneg.mpr ha.le)) hm).trans hs'.le
    have k := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) β)
    rwa [mul_assoc,← Real.rpow_add (dist_pos.mpr heq),sub_add_cancel] at k
  · have e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le h hb.le) he.le
    have b : δ ≤ ε*s^β/2 := min_le_right _ _
    exact (norm_sub_le _ _).trans ((add_le_add (hf' x) (hf' y)).trans (by linarith))

theorem held_field {f : E → V} (hm : 0 ≤ M) (hf : Held α M f) :
    ∃ u : SectionSpace α V, ‖u‖ ≤ M ∧ ∀ x : Node, u.val.1 x = f x.x := by
  have h (x y : Node) : ‖weight α x y • (f x.x - f y.x)‖ ≤ M := by
    by_cases e : x.x = y.x
    · simp [e,hm]
    have hp := Real.rpow_pos_of_pos (dist_pos.mpr e) α
    rw [weight,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr (hf.2 _ _)
  let u := pack (weight α) (fun x => f x.x) M (fun x => hf.1 x.x) h
  exact ⟨u,field_le _ hm (fun x => hf.1 x.x) h,fun _ => rfl⟩

def storeField (α : ℝ) (f : E → V) : SectionSpace α V := by
  classical
  exact if h : ∃ u : SectionSpace α V, ∀ x : Node, u.val.1 x = f x.x then h.choose else 0

lemma store_spec {f : E → V} (hm : 0 ≤ M) (hf : Held α M f) :
    ‖storeField α f‖ ≤ M ∧ ∀ x : Node, (storeField α f).val.1 x = f x.x := by
  obtain ⟨u,h,e⟩ := held_field hm hf
  have ex : ∃ a : SectionSpace α V, ∀ x : Node, a.val.1 x = f x.x := ⟨u,e⟩
  have eq : storeField α f = u := by
    rw [storeField,dif_pos ex]
    exact field_ext _ _ fun x => (ex.choose_spec x).trans (e x).symm
  exact eq.symm ▸ (show ‖u‖ ≤ M ∧ ∀ x : Node, u.val.1 x = f x.x from ⟨h,e⟩)

theorem interpolate {A : Type} {l : Filter A} (hb : 0 < β) (ha : β < α) (hm : 0 ≤ M)
    {f : A → E → V}
    (hd : ∀ᶠ a in l, Held α M (f a))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∀ x, ‖f a x‖ ≤ ε) :
    Tendsto (fun a => storeField β (f a)) l (𝓝 0) ∧
    ∀ᶠ a in l, ∀ x : Node, (storeField β (f a)).val.1 x = f a x.x := by
  have H (ε : ℝ) (he : 0 < ε) : ∀ᶠ a in l, Held β ε (f a) := by
    obtain ⟨δ,hδ,h⟩ := lower_exp (V:=V) hb ha hm he
    filter_upwards [hd,hc δ hδ] with a ha' hc' using h _ ha' hc'
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [H (ε/2) (half_pos hε)] with a ha'
    rw [dist_zero_right]
    exact (store_spec (half_pos hε).le ha').1.trans_lt (half_lt_self hε)
  filter_upwards [H 1 zero_lt_one] with a ha' using (store_spec zero_le_one ha').2

#print axioms interpolate
end PolarVolumes.Spatial

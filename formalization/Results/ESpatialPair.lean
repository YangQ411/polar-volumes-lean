import Results.ESpatialResponse
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {β : ℝ}

def readAt (u : SectionSpace β V) (x : E) := u.val.1 ⟨x⟩

theorem sections_ext {u v : SectionSpace β V} (h : ∀ x, readAt u x = readAt v x) :
    u = v := field_ext _ _ fun x => h x.x

lemma read_bound (u : SectionSpace β V) : Held β ‖u‖ (readAt u) := by
  refine ⟨fun x => point_bound u ⟨x⟩,?_⟩
  intro x y
  by_cases h : x = y
  · rw [h,sub_self,norm_zero]
    positivity
  have hp := Real.rpow_pos_of_pos (dist_pos.mpr h) β
  have hd := diff_bound u ⟨x⟩ ⟨y⟩
  change ‖(dist x y ^ β)⁻¹ • (readAt u x - readAt u y)‖ ≤ ‖u‖ at hd
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at hd
  exact (div_le_iff₀ hp).mp hd

theorem join_exists (β : ℝ) :
    ∃ L : SectionSpace β V × SectionSpace β W →L[ℝ] SectionSpace β (V × W),
      ∀ a x, readAt (L a) x = (readAt a.1 x,readAt a.2 x) := by
  have h (a : SectionSpace β V × SectionSpace β W) :
      ∃ u : SectionSpace β (V × W), ‖u‖ ≤ ‖a‖ ∧
        ∀ x, readAt u x = (readAt a.1 x,readAt a.2 x) := by
    obtain ⟨v,d⟩ := read_bound a.1
    obtain ⟨w,e⟩ := read_bound a.2
    obtain ⟨u,hu,he⟩ := held_field (f:=fun x => (readAt a.1 x,readAt a.2 x))
      (α:=β) (norm_nonneg a) (by
        constructor
        · intro x
          exact max_le ((v x).trans (norm_fst_le _)) ((w x).trans (norm_snd_le _))
        intro x y
        exact max_le
          ((d x y).trans (mul_le_mul_of_nonneg_right (norm_fst_le _) (by positivity)))
          ((e x y).trans (mul_le_mul_of_nonneg_right (norm_snd_le _) (by positivity))))
    exact ⟨u,hu,fun x => he ⟨x⟩⟩
  choose F b v using h
  have s (u v' : SectionSpace β V × SectionSpace β W) : F (u-v') = F u - F v' := by
    apply sections_ext
    intro x
    change readAt _ x = readAt (F u) x - readAt (F v') x
    rw [v,v,v]
    rfl
  obtain ⟨L,hL⟩ := linear_of_sub F 1 s (fun x => by simpa using b x)
  exact ⟨L,fun a x => by rw [hL,v]⟩

theorem constant_exists (β : ℝ) :
    ∃ L : V →L[ℝ] SectionSpace β V, ∀ a x, readAt (L a) x = a := by
  have h (a : V) : ∃ u : SectionSpace β V, ‖u‖ ≤ ‖a‖ ∧ ∀ x, readAt u x = a := by
    obtain ⟨u,hu,he⟩ := held_field (f:=fun _ => a) (α:=β) (norm_nonneg a)
      ⟨fun x => le_rfl,fun x y => by rw [sub_self,norm_zero]; positivity⟩
    exact ⟨u,hu,fun x => he ⟨x⟩⟩
  choose F b v using h
  have s (u v' : V) : F (u-v') = F u - F v' := by
    apply sections_ext
    intro x
    change readAt _ x = readAt (F u) x - readAt (F v') x
    rw [v,v,v]
  obtain ⟨L,hL⟩ := linear_of_sub F 1 s (fun x => by simpa using b x)
  exact ⟨L,fun a x => by rw [hL,v]⟩

#print axioms join_exists
#print axioms constant_exists
end PolarVolumes.Spatial

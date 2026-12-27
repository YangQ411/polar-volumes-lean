import Strengthening.GlobalFields
import Strengthening.GlobalTriangle

/-! Global optimizer fields with the two irrational-mass tests on the unit triangle. -/
noncomputable section
namespace Strengthening
open Wach IntermediateField

namespace UnitTri

def Cases : Prop :=
  (edgeFrame p).Genuine ∧ (edgeFrame p).Inside z ∧ (edgeFrame p).polarArea z = 27/2 ∧
  (∀ s : ℝ, 0 < s →
    GlobalResult p s z ∧ psi p s z = uniform s ∧ F p (uniform s) = s^3/27 ∧
    tupleField (fun i => uniform s i / s) = ⊥ ∧ ℚ⟮F p (uniform s)/s^3⟯ = ⊥ ∧
    tupleField (uniform s) = ℚ⟮s⟯) ∧
  (0 < Real.sqrt 2 ∧ Irrational (Real.sqrt 2) ∧
    ℚ⟮F p (uniform (Real.sqrt 2))⟯ = ℚ⟮Real.sqrt 2⟯ ∧ ℚ⟮Real.sqrt 2⟯ ≠ ⊥) ∧
  (0 < cubeRoot ∧ cubeRoot^3 = 2 ∧ Irrational cubeRoot ∧
    ℚ⟮F p (uniform cubeRoot)⟯ = ⊥ ∧ cubeRoot ∉ ℚ⟮F p (uniform cubeRoot)⟯ ∧
    tupleField (uniform cubeRoot) ≠ ℚ⟮F p (uniform cubeRoot)⟯)

theorem tuple_unif (s : ℝ) : tupleField (uniform s) = ℚ⟮s⟯ := by
  have h : tupleField (uniform s) = ℚ⟮s/3⟯ := by
    apply le_antisymm
    · exact tupleField_le.mpr (fun _ => mem_adjoin_simple_self ℚ (s/3))
    · exact adjoin_simple_le_iff.mpr (tuple_entry (uniform s) 0)
  rw [h,show s/3 = s * algebraMap ℚ ℝ (1/3) by norm_num; ring]
  exact adjoin_simple_mul_algebraMap _ _ (by norm_num)

theorem cases_proved : Cases := by
  refine ⟨genuine,inside,area,?_,?_,?_⟩
  · intro s hs
    refine ⟨II2_global p s z genuine hs inside minimum.1 minimum.2,center s hs,value s,
      ?_,?_,tuple_unif s⟩
    · apply eq_bot_iff.mpr
      apply tupleField_le.mpr
      intro i
      rw [uniform,show s/3/s = 1/3 by field_simp]
      exact mem_bot.mpr ⟨1/3,by norm_num⟩
    · rw [value,show s^3/27/s^3 = 1/27 by field_simp]
      exact adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨1/27,by norm_num⟩)
  · refine ⟨by positivity,irrational_sqrt_two,?_,?_⟩
    · rw [value,show (Real.sqrt 2)^3/27 = Real.sqrt 2 * algebraMap ℚ ℝ (2/27) by
        rw [pow_succ,Real.sq_sqrt (by norm_num)]
        norm_num
        ring]
      exact adjoin_simple_mul_algebraMap _ _ (by norm_num)
    · exact fun e => irrational_sqrt_two (mem_bot.mp (adjoin_simple_eq_bot_iff.mp e))
  · obtain ⟨hp,hc,hi⟩ := cubeRoot_spec
    have he : ℚ⟮F p (uniform cubeRoot)⟯ = ⊥ := by
      rw [value,hc]
      exact adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨2/27,by norm_num⟩)
    have hn : cubeRoot ∉ ℚ⟮F p (uniform cubeRoot)⟯ := by
      rw [he]
      exact fun h => hi (mem_bot.mp h)
    refine ⟨hp,hc,hi,he,hn,?_⟩
    rw [tuple_unif]
    exact fun h => hn (h ▸ mem_adjoin_simple_self ℚ cubeRoot)

end UnitTri

theorem II2_fields {n : ℕ} [NeZero n] (q : Fin n → Pt ℚ) (s : ℝ) (z : Pt ℝ)
    (hq : (edgeFrame (realVertices q)).Genuine) (hs : 0 < s)
    (hz : (edgeFrame (realVertices q)).Inside z)
    (hm : IsMinOn (edgeFrame (realVertices q)).polarArea
      {x | (edgeFrame (realVertices q)).Inside x} z)
    (hu : ∀ x, (edgeFrame (realVertices q)).Inside x →
      IsMinOn (edgeFrame (realVertices q)).polarArea
        {y | (edgeFrame (realVertices q)).Inside y} x → x = z) :
    GlobalResult (realVertices q) s z ∧ FieldResult q s z ∧ UnitTri.Cases :=
  ⟨II2_global _ s z hq hs hz hm hu,global_fields q s z hq hs hz hm hu,UnitTri.cases_proved⟩

end Strengthening

import Sharp.FrameField
import Sharp.FrameOpen
import Sharp.FrameImage

/-! The two-sided frame inverse and its induced substitution. Nonemptiness
is isolated here to avoid any dependency on arithmetic specialization. -/

noncomputable section
namespace Sharp
open RoundTwo.Gen Sharp.Frame

def FramedInverse (m : ℕ) : Prop :=
  (∀ (R : Type) [Field R], InverseLaws m R) ∧
  (∃ s : Param m ℚ, Regular s ∧ Target (row s)) ∧
  Regular (generic m) ∧ Target (row (generic m))

theorem A1 (m : ℕ) (_hm : 1 ≤ m) (hex : ∃ s : Param m ℚ, Regular s) :
    FramedInverse m := by
  have hg := generic_regular hex
  obtain ⟨s,hs⟩ := hex
  exact ⟨fun R _ => inverse_laws m R,⟨s,hs,(from_source hs).1⟩,hg,(from_source hg).1⟩

theorem recovered_generators (m : ℕ) (h : FramedInverse m) (i : Label m) :
    generic m i ∈ IntermediateField.adjoin ℚ (Set.range (flat (row (generic m)))) := by
  have hf := recover_mem (row (generic m)) i
  rw [((h.1 (K m)).1 _ h.2.2.1).2] at hf
  exact hf

theorem A2 (m : ℕ) (hm : 1 ≤ m) (hex : ∃ s : Param m ℚ, Regular s) :
    SubstitutionEquiv (flat (row (generic m))) :=
  generated_equiv _ (recovered_generators m (A1 m hm hex))

#print axioms A1
#print axioms A2
end Sharp

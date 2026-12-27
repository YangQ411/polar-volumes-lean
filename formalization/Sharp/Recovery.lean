import Sharp.Shift
import Sharp.Transfer
import Sharp.Frame
import Sharp.Fans

/-! The chamber for modulus one supplies nonemptiness before specialization.
All subsequent transport uses an equivalence induced by the computed row tuple. -/

noncomputable section
namespace Sharp
open RoundTwo RoundTwo.Gen

theorem regularExample (m : ℕ) : ∃ s : Param m ℚ, Regular s := by
  obtain ⟨s,_,hd,_,hdet,hs,hh⟩ := shift m 1 le_rfl 0
  exact ⟨Int.castRingHom ℚ ∘ s, Frame.regular_map (Int.castRingHom ℚ)
    (by exact Int.cast_injective) (s := s)
    ⟨hd,hdet.ne',fun i => (hh i).ne',fun i => (hs i _ (twoStep i) (Cyclic.rotate_ne m _)).ne'⟩⟩

theorem frameInverse (m : ℕ) (hm : 1 ≤ m) : FramedInverse m :=
  A1 m hm (regularExample m)

theorem frameEquiv (m : ℕ) (hm : 1 ≤ m) :
    SubstitutionEquiv (flat (row (generic m))) :=
  A2 m hm (regularExample m)

theorem scalarLift (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : K m ≃+* K m, (∀ i, e (generic m i) = flat (row (generic m)) i) ∧
      ∃ F U G : Polynomial (Params m), ∃ b c : Params m, Trans.Cleared e F U G b c := by
  obtain ⟨e,he⟩ := (frameEquiv m hm).2.2
  obtain ⟨F,hF⟩ := RoundTwoPlus.scalar m
  exact ⟨e,he,F,Trans.lift e he (frameInverse m hm).2.2.1 F hF⟩

theorem progression (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : K m ≃+* K m, (∀ i, e (generic m i) = flat (row (generic m)) i) ∧
      Trans.Output e := by
  obtain ⟨e,he,F,U,G,b,c,h⟩ := scalarLift m hm
  exact ⟨e,he,F,U,G,b,c,h,Trans.whole h (frameInverse m hm).2.2.1⟩

#print axioms Sharp.frameInverse
#print axioms Sharp.frameEquiv
#print axioms Sharp.scalarLift
#print axioms Sharp.progression
end Sharp

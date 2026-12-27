import Results.GenericValue
import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace RoundTwo.EField
open IntermediateField PolarVolumes.Incidence

/-- A primitive value gives the full set of conjugates, with no repeated
values among embeddings. All degree identities use the same base algebra. -/
theorem conjugates (K E Ω : Type) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] [IsAlgClosed Ω] (f : E) (ht : K⟮f⟯ = ⊤) :
    Module.finrank K K⟮f⟯ = Module.finrank K E ∧
    (minpoly K f).natDegree = Module.finrank K E ∧
    Nat.card (E →ₐ[K] Ω) = Module.finrank K E ∧
    Function.Injective (fun φ : E →ₐ[K] Ω => φ f) ∧
    Set.range (fun φ : E →ₐ[K] Ω => φ f) = (minpoly K f).rootSet Ω := by
  have hd : Module.finrank K K⟮f⟯ = Module.finrank K E := by
    rw [ht, IntermediateField.finrank_top']
  refine ⟨hd,?_,?_,fun {_ _} => separateByValue f ht _ _,
    Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω f⟩
  · rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K f),hd]
  · rw [Nat.card_eq_fintype_card, AlgHom.card]

end RoundTwo.EField

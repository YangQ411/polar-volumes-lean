import RoundTwo.Lengths
import RoundTwo.DFiber

noncomputable section
namespace RoundTwo.Fiber
open Gen PolarVolumes.Incidence

/-- The full generic fiber over an algebraic closure and all complex fibers
on one principal open, including a real point of the strict polygon chamber. -/
theorem R6c_REDUCED (n : ℕ) :
    Generic n ∧ ∃ g : Params n, g ≠ 0 ∧ Meets g ∧
      ∀ a : Index n → ℂ × ℂ, tupleEval ℚ a g ≠ 0 → Good a := by
  refine transfer n (Lengths.R6b_VALID n) ?_
  intro a
  let _ : Algebra (Params n) ℂ := (tupleEval ℚ a).toRingHom.toAlgebra
  exact DIncidence.equivalence a rfl

end RoundTwo.Fiber

import RoundTwo.EJoined
import RoundTwo.EField

/-! # Scalar degree, conjugates and a common open for signed polar area -/
noncomputable section
namespace RoundTwo.Scalar
open Gen PolarVolumes.Incidence

theorem R7_SCALAR (n : ℕ) : EField.Conclusion n :=
  EField.generic n

theorem R7_OPEN (n : ℕ) :
    EReal.Statement n ∧
    ∃ g : Params n, g ≠ 0 ∧ Fiber.Meets g ∧
      (∀ a : Index n → ℂ × ℂ, tupleEval ℚ a g ≠ 0 → EOpen.Separated a) ∧
      EJoined.Membership g := by
  obtain ⟨g,hg,hm,hs⟩ := EOpen.common n
  exact ⟨EReal.real n,g,hg,hm,hs,EJoined.membership (EReal.real n) hs⟩

end RoundTwo.Scalar

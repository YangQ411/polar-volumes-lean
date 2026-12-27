import RoundTwo.EOpen
import RoundTwo.EReal

/-! # The same principal open for both scalar separation and the genuine real minimum -/
noncomputable section
namespace RoundTwo.EJoined
open Gen EOpen PolarVolumes.Incidence PolarVolumes.Area

def Membership {n : ℕ} (g : Params n) : Prop :=
  ∀ (P : Fan (Index n)), P.next = σ n → ∀ b ∈ interior P.body,
    let a := Fiber.liftRows (facets P b)
    tupleEval ℚ a g ≠ 0 → ∀ z ∈ interior P.body, IsMinOn P.polarArea (interior P.body) z →
    algebraMap ℝ ℂ (P.polarArea z) ∈ Set.range (area a) ∧
    ∀ x : Point a, area a x = algebraMap ℝ ℂ (P.polarArea z) →
      x.val = EReal.liftPoint (xy (z - b))

theorem membership {n : ℕ} {g : Params n} (hr : EReal.Statement n)
    (h : ∀ a : Index n → ℂ × ℂ, tupleEval ℚ a g ≠ 0 → Separated a) : Membership g := by
  intro P hn b hb a hg z hz hm
  have hu := (hr.fan P hn b hb).at_min z hz hm
  let x : Point a := ⟨_,hu.validComplex⟩
  have hx : area a x = algebraMap ℝ ℂ (P.polarArea z) := hu.valueComplex
  refine ⟨⟨x,hx⟩,?_⟩
  intro y hy
  exact congrArg Subtype.val ((h a hg).injective (hy.trans hx.symm))

end RoundTwo.EJoined

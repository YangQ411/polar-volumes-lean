import RoundTwo.DExact
import RoundTwo.DIncidence

noncomputable section
namespace RoundTwo.Lengths
open Gen PolarVolumes.Incidence
open scoped TensorProduct RoundTwo.DIncidence

theorem R6b_LENGTH (n : ℕ) : Exact (rows n) :=
  exact_of_boundary _ (Boundary.R6a_BOUNDARY n)

theorem R6b_VALID (n : ℕ) :
    let _ : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
    Module.Finite (K n) (Valid (rows n)) ∧
    Module.finrank (K n) (Valid (rows n)) = budget (n+3) ∧
    Nonempty (Valid (rows n) ≃ₐ[K n] (K n ⊗[Params n] Coord (σ n) ℚ)) := by
  have h := R6b_LENGTH n
  exact ⟨h.finiteValid,valid_rank _ h,DIncidence.equivalence (rows n) (parameter n)⟩

end RoundTwo.Lengths

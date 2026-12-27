import RoundTwo.DGeometricSplit
import RoundTwo.ValidPoints

/-! # Counting actual solutions after splitting the full ND-localized algebra -/

noncomputable section
namespace RoundTwo.DGeometric
open scoped TensorProduct
open Gen
variable {m n : ℕ} {k : Type} [Field k] [CharZero k] (a : Index n → k × k)

theorem geometric (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra ℚ Ω]
    (h : Nonempty ((Ω ⊗[k] Valid a) ≃ₐ[Ω] (Fin m → Ω))) :
    Nonempty (Fin m ≃ {x : Ω × Ω //
      Clearing.localized (σ n) (Cyclic.specialize a (algebraMap k Ω)) 0 x}) := by
  obtain ⟨e⟩ := base_changed_points h
  exact ⟨e.trans (ValidPoints.points a Ω)⟩

theorem specialized (h : Nonempty (Valid a ≃ₐ[k] (Fin m → k))) :
    Nonempty (Fin m ≃ {x : k × k // Clearing.localized (σ n) a 0 x}) := by
  obtain ⟨e⟩ := split_points h
  have hs : Cyclic.specialize a (algebraMap k k) = a := by funext i; rfl
  have hp := ValidPoints.points a k
  rw [hs] at hp
  exact ⟨e.trans hp⟩

end RoundTwo.DGeometric

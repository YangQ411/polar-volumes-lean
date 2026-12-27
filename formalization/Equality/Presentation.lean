import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Equality.Main

noncomputable section
namespace RoundFour
open RoundTwo
variable {n : ℕ} (P : CData n)

open Polynomial in
/-- Explicit input presentation after adjoining a single inverse. -/
theorem input_presentation :
    let f : Polynomial (Critical P) := C (nd P) * X - 1
    ∃ E : Valid P ≃ₐ[Critical P] AdjoinRoot f,
      (∀ q, E (project P q) = AdjoinRoot.of f (Ideal.Quotient.mk (criticalIdeal P) q)) ∧
      E (value P) =
        AdjoinRoot.of f (Ideal.Quotient.mk (criticalIdeal P) (Cyclic.N P.σ P.a P.apex)) ^ 2 *
          AdjoinRoot.root f := by
  intro f
  let E := Localization.awayEquivAdjoin (nd P)
  have he (q) : E (project P q) = AdjoinRoot.of f (Ideal.Quotient.mk (criticalIdeal P) q) :=
    E.commutes _
  have hi : E (IsLocalization.Away.invSelf (nd P)) = AdjoinRoot.root f := by
    have hu : IsUnit (algebraMap (Critical P) (AdjoinRoot f) (nd P)) :=
      .of_mul_eq_one _ (AdjoinRoot.root_isInv (nd P))
    apply hu.mul_left_cancel
    rw [← E.commutes, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, E.commutes]
    exact (AdjoinRoot.root_isInv (nd P)).symm
  exact ⟨E, he, by rw [value, map_mul, map_pow, he, hi]⟩


/-- Multiplication by a common denominator unit transforms a finite basis
into another basis, every member of which has a polynomial representative. -/
theorem input_basis :
    ∃ (B : Module.Basis (Fin (Module.finrank ℚ (Valid P))) ℚ (Valid P))
      (p : Fin (Module.finrank ℚ (Valid P)) → MvPolynomial (Fin 2) ℚ),
      (∀ i, project P (p i) = B i) ∧
      inputPolynomial P = Matrix.charpoly (fun i j => B.repr (value P * B j) i) := by
  have := (valid_bound P).1
  let B₀ := Module.finBasis ℚ (Valid P)
  obtain ⟨u, hu, hx⟩ := common_numerators P (fun i => B₀ i)
  choose p hp using hx
  let B := B₀.map (hu.unit.mulLeftLinearEquiv ℚ (Valid P))
  exact ⟨B, p, hp, value_matrix (value P) B⟩

theorem project_surjective : Function.Surjective (project P) := by
  obtain ⟨B, p, hp, _⟩ := input_basis P
  intro a
  refine ⟨∑ i, B.repr a i • p i, ?_⟩
  rw [map_sum]
  simp only [map_smul, hp]
  exact B.sum_repr a

/-- Equality in the localized quotient is witnessed by an ordinary polynomial identity.
A possibly nonzero exponent allows for torsion before localization. -/
theorem project_eq_iff (p q : MvPolynomial (Fin 2) ℚ) :
    project P p = project P q ↔ ∃ (k : ℕ) (r s : MvPolynomial (Fin 2) ℚ),
      (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a)^k * (p - q) =
        r * Cyclic.F P.σ P.a P.apex 0 + s * Cyclic.F P.σ P.a P.apex 1 := by
  rw [← sub_eq_zero, ← map_sub]
  change algebraMap (Critical P) (Valid P) (Ideal.Quotient.mk (criticalIdeal P) (p-q)) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (nd P)) (Valid P)]
  have step (k : ℕ) :
      nd P ^ k * Ideal.Quotient.mk (criticalIdeal P) (p-q) = 0 ↔
      ∃ (r s : MvPolynomial (Fin 2) ℚ),
        (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a)^k * (p-q) =
          r * Cyclic.F P.σ P.a P.apex 0 + s * Cyclic.F P.σ P.a P.apex 1 := by
    rw [nd, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, criticalIdeal,
      Ideal.mem_span_pair]
    exact exists_congr (fun _ => exists_congr (fun _ => eq_comm))
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := m.property
    change nd P ^ k = m.val at hk
    exact ⟨k, (step k).mp (by rw [hk]; exact hm)⟩
  · rintro ⟨k,hk⟩
    exact ⟨⟨nd P ^ k, k, rfl⟩, (step k).mpr hk⟩

end RoundFour

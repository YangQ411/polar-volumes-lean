import POLY.Irreducibility.HilbertIntegral
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic.IntervalCases

/-! A nontrivial rational consumer of the one-integer theorem, without the progression root. -/
namespace Consumer
open Polynomial

theorem rootB : ∃ t : ℤ, Irreducible ((X : Polynomial ℚ)^2 - C (t : ℚ)) := by
  let x := (X : Polynomial ℚ)
  have hx : Prime x := prime_X
  have hm : (X^2 - C x).Monic := monic_X_pow_sub_C _ (by decide)
  have hirr : Irreducible (X^2 - C x) := by
    apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hx.ne_zero).mpr hx)
    · rw [leadingCoeff_X_pow_sub_C (by decide), Ideal.mem_span_singleton]
      exact fun h => hx.not_isUnit (isUnit_iff_dvd_one.mpr h)
    · intro n hn
      rw [degree_X_pow_sub_C (by decide), Nat.cast_lt] at hn
      interval_cases n <;> simp [coeff_X_pow]
    · rw [degree_X_pow_sub_C (by decide)]
      exact_mod_cast (by decide : 0 < (2:ℕ))
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have h : ¬ x^2 ∣ x := by
        rw [pow_two]
        intro h
        exact hx.not_isUnit (isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hx.ne_zero).mp
          (show x*x ∣ x*1 by simpa using h)))
      simpa [coeff_X_pow] using h
    · exact hm.isPrimitive
  obtain ⟨n, hn⟩ := POLY.Polynomial.exists_irreducible_map_evalRingHom (K := ℚ) hm hirr
  exact ⟨n, by simpa [x, Polynomial.map_sub, Polynomial.map_pow] using hn⟩

end Consumer

import RoundTwo.DBase
import Results.StrictRows
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Independent coefficient, geometry and congruence controls for the specialization interface. -/
noncomputable section
namespace Consumer

open Polynomial RoundTwo.Gen PolarVolumes.Incidence PolarVolumes.Fields

abbrev Ix (k : ℕ) := Index k × Bool

variable {k : ℕ}

def linearTest (i : Ix k) : Polynomial (Params k) :=
  C (MvPolynomial.X i) * X + C 1

theorem linearFacts (i : Ix k) :
    (linearTest i).IsPrimitive ∧ (linearTest i).natDegree = 1 ∧
    (linearTest i).leadingCoeff = MvPolynomial.X i ∧
    Irreducible ((linearTest i).map (algebraMap (Params k) (K k))) := by
  have hn : (MvPolynomial.X i : Params k) ≠ 0 := MvPolynomial.X_ne_zero i
  have hi : Irreducible (linearTest i) := irreducible_C_mul_X_add_C hn isRelPrime_one_right
  have hd : (linearTest i).natDegree = 1 := natDegree_linear hn
  have hp := hi.isPrimitive (by rw [hd]; exact one_ne_zero)
  exact ⟨hp, hd, leadingCoeff_linear hn,
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K k)).mp hi⟩

def squareTest (i : Ix k) : Polynomial (Params k) := X ^ 2 - C (MvPolynomial.X i)

/-- Control A starts with a genuinely irreducible polynomial over the parameter field. -/
theorem squareFacts (i : Ix k) :
    (squareTest i).IsPrimitive ∧ (squareTest i).natDegree = 2 ∧
    Irreducible ((squareTest i).map (algebraMap (Params k) (K k))) := by
  let x : Params k := MvPolynomial.X i
  have hx : Prime x := MvPolynomial.prime_X
  have hm : (squareTest i).Monic := monic_X_pow_sub_C _ (by decide)
  refine ⟨hm.isPrimitive, natDegree_X_pow_sub_C _, ?_⟩
  apply (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K k)).mp
  change Irreducible (X ^ 2 - C x)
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

theorem splitSquare (i : Ix k) (s : ℚ) :
    ¬ Irreducible ((squareTest i).map (MvPolynomial.eval (fun _ => s^2))) := by
  intro hi
  have he : (squareTest i).map (MvPolynomial.eval (fun _ => s^2)) =
      (X - C s) * (X + C s) := by
    simp [squareTest, Polynomial.map_sub, Polynomial.map_pow]
    ring
  rcases hi.isUnit_or_isUnit he with h | h
  · exact not_isUnit_X_sub_C s h
  · exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_add_C]; decide) h

/-- Control B loses degree when the coefficient of the highest power vanishes. -/
theorem degreeLoss (i : Ix k) :
    let q : Polynomial (Params k) := C (MvPolynomial.X i) * X^2 + X + 1
    q.natDegree = 2 ∧ (q.map (MvPolynomial.eval (fun _ => (0:ℚ)))).natDegree = 1 := by
  dsimp only
  constructor
  · simpa using natDegree_quadratic (b := 1) (c := 1)
      (show (MvPolynomial.X i : Params k) ≠ 0 from MvPolynomial.X_ne_zero i)
  · simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- Control C loses a whole relation if its nonzero parameter factor vanishes. -/
theorem contentLoss (i : Ix k) :
    let x : Params k := MvPolynomial.X i
    let e := MvPolynomial.eval (fun _ : Ix k => (0:ℚ))
    x ≠ 0 ∧ (C x * (X : Polynomial (Params k))).map e = 0 ∧
      Irreducible ((X : Polynomial (Params k)).map e) := by
  dsimp only
  refine ⟨MvPolynomial.X_ne_zero _, ?_, ?_⟩
  · simp [Polynomial.map_mul]
  · rw [map_X]; exact irreducible_X

/-- Control D. A degree-preserving irreducible evaluation may still fail strictRows. -/
theorem outside (k : ℕ) :
    let q : Polynomial (Params k) := X
    let p := q.map (MvPolynomial.eval (fun _ => (0:ℚ)))
    Irreducible p ∧ p.natDegree = q.natDegree ∧
      (fun _ => ((0:ℝ),(0:ℝ))) ∉ strictRows (σ k) := by
  dsimp only
  rw [map_X, natDegree_X, natDegree_X]
  refine ⟨irreducible_X, rfl, ?_⟩
  intro h
  simpa [det] using h.1 0

/-- Control E. Arbitrary good residue classes cannot simply be intersected. -/
theorem incompatible : ¬ ∃ z : ℤ, z ≡ 0 [ZMOD 2] ∧ z ≡ 1 [ZMOD 2] := by
  rintro ⟨z,h₀,h₁⟩
  have h := h₀.symm.trans h₁
  norm_num [Int.ModEq] at h

/-- Control F. Zero collapses even the actual historical strict witness. -/
theorem zeroScale (k : ℕ) :
    exampleRows k ∈ strictRows (σ k) ∧ (0:ℝ) • exampleRows k ∉ strictRows (σ k) := by
  refine ⟨strict_nonempty k, ?_⟩
  intro h
  simpa [det] using h.1 0

end Consumer

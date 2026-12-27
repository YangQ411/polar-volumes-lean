import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Degree certificates for the first frequency and the separately eliminated volume.

Both polynomials are primitive and retain degree eight modulo five. We compute
the eighth Frobenius iterate in the quotient, and check Bézout identities at
the proper divisors 1, 2, 4. Every modular calculation is proved by ring
identities using the relation 5 = 0. The integer lift follows the argument
in Results.PentagonDegree. See branches/octic-degree/generate.py.
-/

namespace PolarVolumes.Plus.Octic
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

noncomputable section

private theorem charFive : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5

private theorem coprime_of_remainder {f g r : (ZMod 5)[X]}
    (he : AdjoinRoot.mk f g = AdjoinRoot.mk f r) (hc : IsCoprime f (r - X)) :
    IsCoprime f (g - X) := by
  have hd : f ∣ g - r := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, he, sub_self])
  obtain ⟨k, hk⟩ := hd
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨u - v*k, v, ?_⟩
  linear_combination huv + v * hk

private theorem octic_criterion (f r₂ r₄ : (ZMod 5)[X]) (hd : f.natDegree = 8)
    (cyc : ∀ {R : Type} [CommRing R] [CharP R 5] (φ : (ZMod 5)[X] →+* R),
      φ f = 0 → (φ X)^(5^2 : ℕ) = φ r₂ ∧ (φ X)^(5^4 : ℕ) = φ r₄ ∧
        (φ X)^(5^8 : ℕ) = φ X)
    (h₁ : IsCoprime f (X^5 - X)) (h₂ : IsCoprime f (r₂ - X))
    (h₄ : IsCoprime f (r₄ - X)) : Irreducible f := by
  have hp : 0 < f.natDegree := by rw [hd]; decide
  let := AdjoinRoot.nontrivial f (natDegree_pos_iff_degree_pos.mp hp).ne'
  let : CharP (AdjoinRoot f) 5 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) (AdjoinRoot f)).injective 5
  obtain ⟨c₂, c₄, c₈⟩ := cyc (AdjoinRoot.mk f) (AdjoinRoot.mk_eq_zero.mpr (dvd_refl f))
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hp, hd,
    Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, map_pow, c₈, sub_self]
  · intro m hm hn
    have h : ∀ i : Fin 9, i.val ∣ 8 → i.val ≠ 8 →
        i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by decide
    have le := Nat.le_of_dvd (by decide : 0 < 8) hm
    have cases : m = 1 ∨ m = 2 ∨ m = 4 := h ⟨m, by omega⟩ hm hn
    rcases cases with rfl | rfl | rfl
    · rw [pow_one]
      exact h₁
    · exact coprime_of_remainder (by rw [map_pow, c₂]) h₂
    · exact coprime_of_remainder (by rw [map_pow, c₄]) h₄

private theorem lift_primitive {f : ℤ[X]} (hp : f.IsPrimitive)
    (φ : ℤ →+* (ZMod 5)) (hd : (f.map φ).natDegree = f.natDegree)
    (hi : Irreducible (f.map φ)) : Irreducible f := by
  refine ⟨hi.not_isUnit ∘ IsUnit.map (mapRingHom φ), fun a b h => ?_⟩
  have hm := (congrArg (Polynomial.map φ) h).trans (Polynomial.map_mul φ)
  have hz : a.map φ * b.map φ ≠ 0 := hm ▸ hi.ne_zero
  have ha : a.map φ ≠ 0 := left_ne_zero_of_mul hz
  have hb : b.map φ ≠ 0 := right_ne_zero_of_mul hz
  have ha' : a ≠ 0 := by rintro rfl; simp at ha
  have hb' : b ≠ 0 := by rintro rfl; simp at hb
  rw [hm, h, natDegree_mul ha hb, natDegree_mul ha' hb'] at hd
  have l : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have r : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  have u : ∀ c : ℤ[X], c ∣ f → c.natDegree = 0 → IsUnit c := by
    intro c hc hc0
    have eq := eq_C_of_natDegree_eq_zero hc0
    rw [eq] at hc ⊢
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp hp _ hc)
  rcases hi.isUnit_or_isUnit hm with hl | hr
  · have := natDegree_eq_zero_of_isUnit hl
    exact Or.inl (u a (h ▸ dvd_mul_right a b) (by omega))
  · have := natDegree_eq_zero_of_isUnit hr
    exact Or.inr (u b (h ▸ dvd_mul_left b a) (by omega))

namespace Coord

def red : (ZMod 5)[X] := 4*X^8 + 2*X^7 + 4*X^6 + 4*X^5 + X^4 + 3*X^3 + 2*X^2 + 3*X + 4

theorem redDegree : red.natDegree = 8 := by
  unfold red
  compute_degree!

def remTwo : (ZMod 5)[X] := 4*X^7 + 2*X^6 + 2*X^5 + 4*X^4 + 3*X

def remFour : (ZMod 5)[X] := 2*X^7 + X^6 + X^5 + 4*X^4 + 2*X + 3

set_option maxHeartbeats 5000000 in
private theorem cycle {R : Type} [CommRing R] [CharP R 5] (φ : (ZMod 5)[X] →+* R)
    (h : φ red = 0) :
    (φ X)^(5^2 : ℕ) = φ remTwo ∧ (φ X)^(5^4 : ℕ) = φ remFour ∧
      (φ X)^(5^8 : ℕ) = φ X := by
  let x := φ X
  have hx : 4*x^8 + 2*x^7 + 4*x^6 + 4*x^5 + x^4 + 3*x^3 + 2*x^2 + 3*x + 4 = 0 := by
    simpa only [red, x, map_pow, map_add, map_mul, map_ofNat, map_one] using h
  have h5 : (5 : R) = 0 := CharP.cast_eq_zero _ 5
  have b2 : (x^5)^2 = 3*x^7 + x^6 + 2*x^5 + x^4 + x^3 + x^2 + 2*x + 2 := by
    linear_combination (4*x^2 + 3*x + 2) * hx + (-3*x^10 - 4*x^9 - 6*x^8 - 7*x^7 - 5*x^6 - 5*x^5 - 4*x^4 - 5*x^3 - 6*x^2 - 4*x - 2) * h5
  have b3 : (x^5)^3 = 3*x^7 + 2*x^6 + 3*x^5 + 3*x^4 + 4*x^2 + 2*x + 2 := by
    conv_lhs => rw [show 3 = 2 + 1 by rfl, pow_succ]
    rw [b2]
    linear_combination (2*x^4 + 3*x^3 + 2*x^2 + 3*x + 2) * hx + (-x^12 - 3*x^11 - 4*x^10 - 7*x^9 - 7*x^8 - 7*x^7 - 7*x^6 - 6*x^5 - 7*x^4 - 6*x^3 - 5*x^2 - 4*x - 2) * h5
  have b4 : (x^5)^4 = 2*x^6 + 2*x^5 + 2*x^4 + 4*x^3 + 2*x + 3 := by
    conv_lhs => rw [show 4 = 3 + 1 by rfl, pow_succ]
    rw [b3]
    linear_combination (2*x^4 + 2*x^3 + 4*x^2 + x + 3) * hx + (-x^12 - 2*x^11 - 5*x^10 - 5*x^9 - 8*x^8 - 6*x^7 - 6*x^6 - 7*x^5 - 6*x^4 - 7*x^3 - 5*x^2 - 3*x - 3) * h5
  have b5 : (x^5)^5 = 4*x^7 + 2*x^6 + 2*x^5 + 4*x^4 + 3*x := by
    conv_lhs => rw [show 5 = 4 + 1 by rfl, pow_succ]
    rw [b4]
    linear_combination (3*x^3 + 4*x^2 + 3*x) * hx + (-2*x^11 - 4*x^10 - 6*x^9 - 6*x^8 - 7*x^7 - 5*x^6 - 4*x^5 - 6*x^4 - 6*x^3 - 5*x^2 - 3*x) * h5
  have b6 : (x^5)^6 = 4*x^7 + 4*x^5 + 3*x^4 + x^2 + 3*x + 2 := by
    conv_lhs => rw [show 6 = 5 + 1 by rfl, pow_succ]
    rw [b5]
    linear_combination (x^4 + 2*x^2 + 4*x + 2) * hx + (-2*x^10 - 4*x^9 - 5*x^8 - 7*x^7 - 5*x^6 - 5*x^5 - 5*x^4 - 4*x^3 - 5*x^2 - 5*x - 2) * h5
  have b7 : (x^5)^7 = 4*x^7 + 2*x^6 + 2*x^4 + 4*x^3 + 4 := by
    conv_lhs => rw [show 7 = 6 + 1 by rfl, pow_succ]
    rw [b6]
    linear_combination (x^4 + 2*x^3 + 4*x^2 + 2*x + 4) * hx + (-2*x^11 - 4*x^10 - 5*x^9 - 9*x^8 - 8*x^7 - 7*x^6 - 7*x^5 - 6*x^4 - 8*x^3 - 6*x^2 - 4*x - 4) * h5
  have f1 : x^(5^1 : ℕ) = x^5 := by rw [pow_one]
  have f2 : x^(5^2 : ℕ) = 4*x^7 + 2*x^6 + 2*x^5 + 4*x^4 + 3*x := by
    rw [show (5^2 : ℕ) = 5^1 * 5 from pow_succ 5 1, pow_mul, f1, ← frobenius_def]
    simp only [map_pow]
    rw [frobenius_def]
    simp only [b5]
  have f3 : x^(5^3 : ℕ) = 2*x^7 + 3*x^5 + 2*x^3 + 2*x^2 + 2 := by
    rw [show (5^3 : ℕ) = 5^2 * 5 from pow_succ 5 2, pow_mul, f2, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b4, b5, b6, b7]
    linear_combination (6*x^7 + 4*x^6 + 4*x^5 + 6*x^4 + 6*x^3 + 4*x + 6) * h5
  have f4 : x^(5^4 : ℕ) = 2*x^7 + x^6 + x^5 + 4*x^4 + 2*x + 3 := by
    rw [show (5^4 : ℕ) = 5^3 * 5 from pow_succ 5 3, pow_mul, f3, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b5, b7]
    linear_combination (6*x^7 + 3*x^6 + 3*x^5 + 4*x^4 + 2*x^3 + 2*x^2 + 3*x + 3) * h5
  have f5 : x^(5^5 : ℕ) = x^7 + 4*x^6 + x^5 + 4*x^4 + 4*x^3 + x^2 + 4*x := by
    rw [show (5^5 : ℕ) = 5^4 * 5 from pow_succ 5 4, pow_mul, f4, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b4, b5, b6, b7]
    linear_combination (3*x^7 + 2*x^6 + 3*x^5 + 3*x^4 + 4*x^3 + 2*x + 5) * h5
  have f6 : x^(5^6 : ℕ) = 4*x^7 + x^6 + 4*x^5 + 4*x^4 + x^3 + x^2 + 3*x + 4 := by
    rw [show (5^6 : ℕ) = 5^5 * 5 from pow_succ 5 5, pow_mul, f5, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7]
    linear_combination (7*x^7 + 4*x^6 + 8*x^5 + 7*x^4 + 4*x^3 + 4*x^2 + 6*x + 6) * h5
  have f7 : x^(5^7 : ℕ) = 2*x^7 + 2*x^6 + 3*x^5 + 4*x^4 + 3*x^3 + x^2 + 2*x + 3 := by
    rw [show (5^7 : ℕ) = 5^6 * 5 from pow_succ 5 6, pow_mul, f6, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7]
    linear_combination (8*x^7 + 5*x^6 + 5*x^5 + 7*x^4 + 6*x^3 + x^2 + 5*x + 7) * h5
  have f8 : x^(5^8 : ℕ) = x := by
    rw [show (5^8 : ℕ) = 5^7 * 5 from pow_succ 5 7, pow_mul, f7, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7]
    linear_combination (8*x^7 + 5*x^6 + 7*x^5 + 8*x^4 + 5*x^3 + 3*x^2 + 6*x + 7) * h5
  refine ⟨?_, ?_, f8⟩
  · simpa only [remTwo, x, map_pow, map_add, map_mul, map_ofNat, map_one] using f2
  · simpa only [remFour, x, map_pow, map_add, map_mul, map_ofNat, map_one] using f4

set_option maxHeartbeats 2000000 in
theorem red_irreducible : Irreducible red := by
  apply octic_criterion red remTwo remFour redDegree cycle
  · refine ⟨4*X^4 + X^3 + 2*X^2 + 2*X + 4, 4*X^7 + 3*X^6 + 4*X^5 + 3*X^4 + 3*X^3 + X^2 + 2*X, ?_⟩
    unfold red
    linear_combination (4*X^12 + 3*X^11 + 6*X^10 + 7*X^9 + 7*X^8 + 7*X^7 + 7*X^6 + 7*X^5 + 6*X^4 + 5*X^3 + 4*X^2 + 4*X + 3) * charFive
  · refine ⟨4*X^5 + 4*X^4 + 2*X^3 + 2*X^2 + 3*X + 4, X^6 + X^5 + X^4 + 2*X^3 + 4*X^2 + 3, ?_⟩
    unfold red remTwo
    linear_combination (4*X^13 + 6*X^12 + 8*X^11 + 12*X^10 + 14*X^9 + 14*X^8 + 16*X^7 + 16*X^6 + 13*X^5 + 11*X^4 + 8*X^3 + 5*X^2 + 6*X + 3) * charFive
  · refine ⟨4*X^6 + 4*X^5 + X^4 + 3*X^3 + 3*X^2 + 4*X + 2, 2*X^7 + 2*X^6 + 4*X^5 + 3*X^3 + X^2 + 4*X + 1, ?_⟩
    unfold red remFour
    linear_combination (4*X^14 + 6*X^13 + 8*X^12 + 12*X^11 + 12*X^10 + 15*X^9 + 15*X^8 + 17*X^7 + 17*X^6 + 15*X^5 + 8*X^4 + 9*X^3 + 7*X^2 + 7*X + 2) * charFive

def generator : ℤ[X] := 144*X^8 + 1297*X^7 - 3451*X^6 - 63651*X^5 - 128349*X^4 + 502308*X^3 + 2191212*X^2 + 2421738*X + 419904

theorem generator_degree : generator.natDegree = 8 := by
  unfold generator
  compute_degree!

theorem generator_primitive : generator.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r h
  have ha := (C_dvd_iff_dvd_coeff _ _).mp h 7
  have hb := (C_dvd_iff_dvd_coeff _ _).mp h 8
  have hc : IsCoprime (generator.coeff 7) (generator.coeff 8) := by
    refine ⟨1, -9, ?_⟩
    simp only [generator, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X]
    norm_num
  exact hc.isUnit_of_dvd' ha hb

set_option maxHeartbeats 1000000 in
theorem generator_map : generator.map (Int.castRingHom (ZMod 5)) = red := by
  simp only [generator, red, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  linear_combination (28*X^8 + 259*X^7 - 691*X^6 - 12731*X^5 - 25670*X^4 + 100461*X^3 + 438242*X^2 + 484347*X + 83980) * charFive

theorem irreducible_integral : Irreducible generator := by
  apply lift_primitive generator_primitive (Int.castRingHom (ZMod 5))
  · rw [generator_map, redDegree, generator_degree]
  · rw [generator_map]
    exact red_irreducible

theorem irreducible_rational : Irreducible (generator.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast generator_primitive).mp irreducible_integral

open IntermediateField

theorem root_degree {E : Type*} [Field E] [Algebra ℚ E] (x : E)
    (h : 144*x^8 + 1297*x^7 - 3451*x^6 - 63651*x^5 - 128349*x^4 + 502308*x^3 + 2191212*x^2 + 2421738*x + 419904 = 0) :
    IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ = 8 := by
  have hz : aeval x (generator.map (Int.castRingHom ℚ)) = 0 := by
    simpa [generator, map_ofNat] using h
  have hi := irreducible_rational
  have ha : IsAlgebraic ℚ x := ⟨_,hi.ne_zero,hz⟩
  refine ⟨ha.isIntegral, ?_⟩
  rw [IntermediateField.adjoin.finrank ha.isIntegral, ← minpoly.eq_of_irreducible hi hz,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective, generator_degree]

end Coord

namespace Value

def red : (ZMod 5)[X] := 3*X^8 + 2*X^7 + 4*X^6 + 4*X^5 + X^4 + 3*X^2 + X + 3

theorem redDegree : red.natDegree = 8 := by
  unfold red
  compute_degree!

def remTwo : (ZMod 5)[X] := 3*X^7 + X^6 + X^5 + 2*X^4 + 4*X^3 + 3*X^2 + 2*X + 4

def remFour : (ZMod 5)[X] := 3*X^7 + 2*X^6 + 4*X^5 + 4*X^4 + 4*X^2 + 2*X + 4

set_option maxHeartbeats 5000000 in
private theorem cycle {R : Type} [CommRing R] [CharP R 5] (φ : (ZMod 5)[X] →+* R)
    (h : φ red = 0) :
    (φ X)^(5^2 : ℕ) = φ remTwo ∧ (φ X)^(5^4 : ℕ) = φ remFour ∧
      (φ X)^(5^8 : ℕ) = φ X := by
  let x := φ X
  have hx : 3*x^8 + 2*x^7 + 4*x^6 + 4*x^5 + x^4 + 3*x^2 + x + 3 = 0 := by
    simpa only [red, x, map_pow, map_add, map_mul, map_ofNat, map_one] using h
  have h5 : (5 : R) = 0 := CharP.cast_eq_zero _ 5
  have b2 : (x^5)^2 = 2*x^7 + x^6 + 4*x^5 + 3*x^4 + 2*x^3 + 4*x^2 + 3*x + 2 := by
    linear_combination (2*x^2 + 2*x + 1) * hx + (-x^10 - 2*x^9 - 3*x^8 - 4*x^7 - 3*x^6 - 2*x^5 - 2*x^4 - 2*x^3 - 3*x^2 - 2*x - 1) * h5
  have b3 : (x^5)^3 = 3*x^7 + 2*x^6 + 2*x^5 + x^4 + x^3 + x^2 + x := by
    conv_lhs => rw [show 3 = 2 + 1 by rfl, pow_succ]
    rw [b2]
    linear_combination (4*x^4 + x^3 + 2*x^2 + 3*x) * hx + (-2*x^12 - 2*x^11 - 4*x^10 - 6*x^9 - 4*x^8 - 4*x^7 - 5*x^6 - 2*x^5 - 4*x^4 - 3*x^3 - 2*x^2 - 2*x) * h5
  have b4 : (x^5)^4 = 3*x^7 + 4*x^6 + x^5 + 2*x^4 + 4*x^3 + x^2 + 3*x + 4 := by
    conv_lhs => rw [show 4 = 3 + 1 by rfl, pow_succ]
    rw [b3]
    linear_combination (x^4 + x^2 + 2) * hx + (-x^10 - x^9 - 2*x^8 - 2*x^7 - 3*x^6 - 2*x^5 - 2*x^4 - x^3 - 2*x^2 - x - 2) * h5
  have b5 : (x^5)^5 = 3*x^7 + x^6 + x^5 + 2*x^4 + 4*x^3 + 3*x^2 + 2*x + 4 := by
    conv_lhs => rw [show 5 = 4 + 1 by rfl, pow_succ]
    rw [b4]
    linear_combination (x^4 + 4*x^3 + 3*x^2 + 2*x + 2) * hx + (-2*x^11 - 4*x^10 - 6*x^9 - 7*x^8 - 6*x^7 - 4*x^6 - 4*x^5 - 4*x^4 - 5*x^3 - 4*x^2 - 2*x - 2) * h5
  have b6 : (x^5)^6 = x^7 + x^6 + 3*x^4 + 2*x^3 + 3*x := by
    conv_lhs => rw [show 6 = 5 + 1 by rfl, pow_succ]
    rw [b5]
    linear_combination (x^4 + 3*x^3 + 2*x^2 + 4*x) * hx + (-2*x^11 - 3*x^10 - 6*x^9 - 5*x^8 - 5*x^7 - 4*x^6 - 2*x^5 - 3*x^4 - 5*x^3 - 2*x^2 - 3*x) * h5
  have b7 : (x^5)^7 = x^4 + 2*x^3 + 2*x := by
    conv_lhs => rw [show 7 = 6 + 1 by rfl, pow_succ]
    rw [b6]
    linear_combination (2*x^4 + 4*x^3 + 3*x^2 + x) * hx + (-x^12 - 3*x^11 - 5*x^10 - 6*x^9 - 6*x^8 - 4*x^7 - 2*x^6 - 3*x^5 - 4*x^4 - 4*x^3 - 2*x^2 - x) * h5
  have f1 : x^(5^1 : ℕ) = x^5 := by rw [pow_one]
  have f2 : x^(5^2 : ℕ) = 3*x^7 + x^6 + x^5 + 2*x^4 + 4*x^3 + 3*x^2 + 2*x + 4 := by
    rw [show (5^2 : ℕ) = 5^1 * 5 from pow_succ 5 1, pow_mul, f1, ← frobenius_def]
    simp only [map_pow]
    rw [frobenius_def]
    simp only [b5]
  have f3 : x^(5^3 : ℕ) = 3*x^7 + x^6 + x^2 + 2 := by
    rw [show (5^3 : ℕ) = 5^2 * 5 from pow_succ 5 2, pow_mul, f2, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7]
    linear_combination (5*x^7 + 4*x^6 + 5*x^5 + 5*x^4 + 6*x^3 + 4*x^2 + 6*x + 4) * h5
  have f4 : x^(5^4 : ℕ) = 3*x^7 + 2*x^6 + 4*x^5 + 4*x^4 + 4*x^2 + 2*x + 4 := by
    rw [show (5^4 : ℕ) = 5^3 * 5 from pow_succ 5 3, pow_mul, f3, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b6, b7]
    linear_combination (x^4 + 2*x^3 + 2*x) * h5
  have f5 : x^(5^5 : ℕ) = 4*x^7 + x^6 + x^5 + 2*x^4 + 2*x^2 + 4*x + 4 := by
    rw [show (5^5 : ℕ) = 5^4 * 5 from pow_succ 5 4, pow_mul, f4, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b4, b5, b6, b7]
    linear_combination (6*x^7 + 5*x^6 + 5*x^5 + 7*x^4 + 10*x^3 + 6*x^2 + 8*x + 8) * h5
  have f6 : x^(5^6 : ℕ) = 4*x^7 + 2*x^6 + 4*x^4 + x^3 + 3*x^2 := by
    rw [show (5^6 : ℕ) = 5^5 * 5 from pow_succ 5 5, pow_mul, f5, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b4, b5, b6, b7]
    linear_combination (2*x^7 + 2*x^6 + 3*x^5 + 3*x^4 + 5*x^3 + 2*x^2 + 5*x + 4) * h5
  have f7 : x^(5^7 : ℕ) = 3*x^7 + 3*x^6 + 3*x^5 + 3*x^4 + 2*x^2 + x + 2 := by
    rw [show (5^7 : ℕ) = 5^6 * 5 from pow_succ 5 6, pow_mul, f6, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b6, b7]
    linear_combination (4*x^7 + 4*x^6 + 3*x^5 + 5*x^4 + 7*x^3 + 3*x^2 + 7*x + 4) * h5
  have f8 : x^(5^8 : ℕ) = x := by
    rw [show (5^8 : ℕ) = 5^7 * 5 from pow_succ 5 7, pow_mul, f7, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b4, b5, b6, b7]
    linear_combination (5*x^7 + 4*x^6 + 3*x^5 + 6*x^4 + 8*x^3 + 4*x^2 + 7*x + 6) * h5
  refine ⟨?_, ?_, f8⟩
  · simpa only [remTwo, x, map_pow, map_add, map_mul, map_ofNat, map_one] using f2
  · simpa only [remFour, x, map_pow, map_add, map_mul, map_ofNat, map_one] using f4

set_option maxHeartbeats 2000000 in
theorem red_irreducible : Irreducible red := by
  apply octic_criterion red remTwo remFour redDegree cycle
  · refine ⟨4*X^4 + 3*X^3 + X^2 + X + 2, 3*X^7 + 3*X^6 + 2*X^4 + 3*X^2, ?_⟩
    unfold red
    linear_combination (3*X^12 + 4*X^11 + 5*X^10 + 7*X^9 + 5*X^8 + 3*X^7 + 5*X^6 + 4*X^5 + 4*X^4 + 2*X^3 + 2*X^2 + X + 1) * charFive
  · refine ⟨2*X^6 + 2*X^5 + 4*X^4 + X^3 + X^2 + X + 2, 3*X^7 + 4*X^6 + 3*X^5 + 2*X^3, ?_⟩
    unfold red remTwo
    linear_combination (3*X^14 + 5*X^13 + 8*X^12 + 8*X^11 + 12*X^10 + 12*X^9 + 11*X^8 + 10*X^7 + 12*X^6 + 8*X^5 + 4*X^4 + 3*X^3 + 2*X^2 + X + 1) * charFive
  · refine ⟨2*X^6 + X^4 + 3*X^2 + 2, 3*X^7 + 4*X^5 + 3*X^3 + 2*X^2 + 2*X, ?_⟩
    unfold red remFour
    linear_combination (3*X^14 + 2*X^13 + 7*X^12 + 6*X^11 + 8*X^10 + 10*X^9 + 10*X^8 + 14*X^7 + 8*X^6 + 9*X^5 + 5*X^4 + 5*X^3 + 5*X^2 + 2*X + 1) * charFive

def generator : ℤ[X] := 46851670947760128*X^8 + 51679835254962432*X^7 + 5771727769096224*X^6 - 1334000041189866*X^5 - 230515042144959*X^4 - 9735462495405*X^3 - 124667278727*X^2 - 504634009*X - 248832

theorem generator_degree : generator.natDegree = 8 := by
  unfold generator
  compute_degree!

theorem generator_primitive : generator.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r h
  have ha := (C_dvd_iff_dvd_coeff _ _).mp h 1
  have hb := (C_dvd_iff_dvd_coeff _ _).mp h 2
  have hc : IsCoprime (generator.coeff 1) (generator.coeff 2) := by
    refine ⟨86878502237, -351670842, ?_⟩
    simp only [generator, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X]
    norm_num
  exact hc.isUnit_of_dvd' ha hb

set_option maxHeartbeats 1000000 in
theorem generator_map : generator.map (Int.castRingHom (ZMod 5)) = red := by
  simp only [generator, red, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  linear_combination (9370334189552025*X^8 + 10335967050992486*X^7 + 1154345553819244*X^6 - 266800008237974*X^5 - 46103008428992*X^4 - 1947092499081*X^3 - 24933455746*X^2 - 100926802*X - 49767) * charFive

theorem irreducible_integral : Irreducible generator := by
  apply lift_primitive generator_primitive (Int.castRingHom (ZMod 5))
  · rw [generator_map, redDegree, generator_degree]
  · rw [generator_map]
    exact red_irreducible

theorem irreducible_rational : Irreducible (generator.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast generator_primitive).mp irreducible_integral

open IntermediateField

theorem root_degree {E : Type*} [Field E] [Algebra ℚ E] (x : E)
    (h : 46851670947760128*x^8 + 51679835254962432*x^7 + 5771727769096224*x^6 - 1334000041189866*x^5 - 230515042144959*x^4 - 9735462495405*x^3 - 124667278727*x^2 - 504634009*x - 248832 = 0) :
    IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ = 8 := by
  have hz : aeval x (generator.map (Int.castRingHom ℚ)) = 0 := by
    simpa [generator, map_ofNat] using h
  have hi := irreducible_rational
  have ha : IsAlgebraic ℚ x := ⟨_,hi.ne_zero,hz⟩
  refine ⟨ha.isIntegral, ?_⟩
  rw [IntermediateField.adjoin.finrank ha.isIntegral, ← minpoly.eq_of_irreducible hi hz,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective, generator_degree]

end Value

end
end PolarVolumes.Plus.Octic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact degree certificate for the primitive pentagon generator.

The coprimality identity is an explicit Bézout witness. In `cycle`, the
first ten reductions compute the Frobenius images of the monomial basis.
The next ten steps apply these reductions linearly, yielding x^(23^11)=x.
Every reduction is an integer polynomial identity modulo the two relations
`red(x) = 0` and `23 = 0`. The lift uses coprimality of coefficients 4 and 7
and rules out nontrivial factors by preservation of degree.
-/

namespace PolarVolumes.PentagonDegree
open Polynomial
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

noncomputable section

def red : (ZMod 23)[X] := 19*X^11 + 15*X^10 + 19*X^9 + 22*X^8 + 18*X^7 + 22*X^6 + 17*X^5 + 22*X^4 + 9*X^3 + 5*X^2 + 9*X + 14

theorem redDegree : red.natDegree = 11 := by
  unfold red
  compute_degree!

theorem characteristic : (23 : (ZMod 23)[X]) = 0 := by
  exact CharP.cast_eq_zero _ 23

set_option maxHeartbeats 1800000 in
theorem coprime23 : IsCoprime red (X ^ 23 - X) := by
  refine ⟨13*X^22 + 15*X^21 + 8*X^20 + 20*X^19 + 15*X^18 + 4*X^17 + 3*X^16 + 6*X^15 + 3*X^14 + 4*X^13 + 2*X^12 + 4*X^11 + 4*X^10 + 21*X^9 + 13*X^8 + 7*X^7 + 10*X^6 + 13*X^5 + 17*X^4 + 6*X^3 + 13*X^2 + 11*X + 5, 6*X^10 + 3*X^9 + 20*X^8 + 10*X^7 + 10*X^6 + 13*X^5 + 4*X^4 + 14*X^3 + 2*X^2 + 7*X + 15, ?_⟩
  unfold red
  linear_combination (11*X^33 + 21*X^32 + 28*X^31 + 47*X^30 + 57*X^29 + 62*X^28 + 67*X^27 + 72*X^26 + 69*X^25 + 62*X^24 + 61*X^23 + 59*X^22 + 48*X^21 + 56*X^20 + 65*X^19 + 60*X^18 + 62*X^17 + 67*X^16 + 81*X^15 + 79*X^14 + 91*X^13 + 88*X^12 + 81*X^11 + 81*X^10 + 78*X^9 + 64*X^8 + 47*X^7 + 42*X^6 + 35*X^5 + 24*X^4 + 13*X^3 + 13*X^2 + 8*X + 3) * characteristic

set_option maxHeartbeats 20000000 in
theorem cycle {R : Type} [CommRing R] [CharP R 23] (x : R)
    (hx : 19*x^11 + 15*x^10 + 19*x^9 + 22*x^8 + 18*x^7 + 22*x^6 + 17*x^5 + 22*x^4 + 9*x^3 + 5*x^2 + 9*x + 14 = 0) : x ^ (23 ^ 11 : ℕ) = x := by
  have h23 : (23 : R) = 0 := CharP.cast_eq_zero _ 23
  have b1 : (x^23)^1 = 5*x^10 + 9*x^9 + 8*x^8 + 22*x^7 + 2*x^6 + 11*x^5 + x^4 + 11*x^3 + 5*x^2 + 15*x + 7 := by
    rw [pow_one]
    linear_combination (17*x^12 + 12*x^11 + 5*x^10 + 14*x^9 + 6*x^8 + 11*x^7 + 20*x^6 + 10*x^5 + 20*x^4 + 19*x^3 + 4*x^2 + 5*x + 11) * hx + (-14*x^23 - 21*x^22 - 26*x^21 - 41*x^20 - 43*x^19 - 55*x^18 - 70*x^17 - 77*x^16 - 90*x^15 - 94*x^14 - 97*x^13 - 104*x^12 - 99*x^11 - 90*x^10 - 81*x^9 - 68*x^8 - 60*x^7 - 46*x^6 - 33*x^5 - 33*x^4 - 19*x^3 - 7*x^2 - 8*x - 7) * h23
  have b1' : x^23 = 5*x^10 + 9*x^9 + 8*x^8 + 22*x^7 + 2*x^6 + 11*x^5 + x^4 + 11*x^3 + 5*x^2 + 15*x + 7 := by simpa only [pow_one] using b1
  have b2 : (x^23)^2 = 4*x^9 + 8*x^8 + 5*x^7 + 8*x^6 + 22*x^5 + 6*x^4 + 14*x^3 + 22*x^2 + 6*x + 9 := by
    conv_lhs => rw [show 2 = 1 + 1 by rfl, pow_succ]
    rw [b1, b1']
    linear_combination (11*x^9 + 13*x^8 + 9*x^7 + 19*x^6 + 2*x^4 + 15*x^3 + x + 16) * hx + (-8*x^20 - 14*x^19 - 18*x^18 - 27*x^17 - 20*x^16 - 25*x^15 - 28*x^14 - 38*x^13 - 24*x^12 - 38*x^11 - 9*x^10 - 23*x^9 - 20*x^7 - 13*x^6 - 5*x^5 - 7*x^4 - 3*x^3 + 8*x^2 + 2*x - 8) * h23
  have b3 : (x^23)^3 = 3*x^10 + 10*x^9 + 9*x^8 + 9*x^7 + 17*x^6 + 2*x^5 + 9*x^4 + 5*x^3 + 7*x^2 + 14*x + 19 := by
    conv_lhs => rw [show 3 = 2 + 1 by rfl, pow_succ]
    rw [b2, b1']
    linear_combination (18*x^8 + 14*x^7 + 8*x^6 + 4*x^5 + 6*x^4 + 17*x^3 + 4*x^2 + 13) * hx + (-14*x^19 - 20*x^18 - 25*x^17 - 27*x^16 - 24*x^15 - 37*x^14 - 31*x^13 - 22*x^12 - 34*x^11 - 8*x^10 - 9*x^9 - 19*x^8 - 10*x^7 - 2*x^6 + 9*x^5 - 5*x^4 + 7*x^3 + 7*x^2 + 2*x - 6) * h23
  have b4 : (x^23)^4 = 2*x^10 + 9*x^9 + 3*x^8 + 11*x^7 + 2*x^6 + 4*x^5 + 5*x^3 + 3*x^2 + 9*x + 1 := by
    conv_lhs => rw [show 4 = 3 + 1 by rfl, pow_succ]
    rw [b3, b1']
    linear_combination (2*x^9 + 17*x^8 + 22*x^7 + 20*x^6 + 5*x^5 + 11*x^4 + 14*x^3 + 21*x^2 + 16) * hx + (-1*x^20 - 12*x^19 - 24*x^18 - 35*x^17 - 33*x^16 - 44*x^15 - 54*x^14 - 63*x^13 - 72*x^12 - 67*x^11 - 55*x^10 - 34*x^9 - 45*x^8 - 27*x^7 - 38*x^6 - 10*x^5 - 17*x^4 - 5*x^3 - 1*x^2 + 10*x - 4) * h23
  have b5 : (x^23)^5 = 15*x^10 + 22*x^9 + 6*x^8 + 11*x^7 + 4*x^6 + 3*x^5 + 19*x^4 + 4*x^3 + 12*x^2 + 14*x + 20 := by
    conv_lhs => rw [show 5 = 4 + 1 by rfl, pow_succ]
    rw [b4, b1']
    linear_combination (9*x^9 + 18*x^8 + 19*x^7 + 13*x^6 + 5*x^5 + 16*x^4 + 19*x^3 + 3*x^2 + 2*x + 4) * hx + (-7*x^20 - 18*x^19 - 30*x^18 - 38*x^17 - 38*x^16 - 58*x^15 - 64*x^14 - 75*x^13 - 69*x^12 - 68*x^11 - 45*x^10 - 50*x^9 - 39*x^8 - 41*x^7 - 19*x^6 - 15*x^5 - 15*x^4 - 9*x^3 + 3*x^2 - 3) * h23
  have b6 : (x^23)^6 = 18*x^10 + 7*x^9 + 19*x^8 + 13*x^7 + 18*x^6 + 19*x^4 + 13*x^3 + x^2 + 3*x + 17 := by
    conv_lhs => rw [show 6 = 5 + 1 by rfl, pow_succ]
    rw [b5, b1']
    linear_combination (10*x^9 + 5*x^8 + 8*x^7 + x^6 + 13*x^5 + 9*x^4 + 12*x^3 + 13*x^2 + 14*x + 17) * hx + (-5*x^20 - 3*x^18 + 7*x^17 - 1*x^16 - 17*x^15 - 17*x^14 - 35*x^13 - 31*x^12 - 30*x^11 - 26*x^10 - 30*x^9 - 34*x^8 - 18*x^7 - 34*x^6 - 15*x^5 - 17*x^4 - 1*x^3 + 2*x - 5) * h23
  have b7 : (x^23)^7 = 10*x^10 + 17*x^9 + 9*x^8 + 21*x^7 + 6*x^6 + 21*x^5 + 2*x^4 + 9*x^3 + 13*x^2 + 5*x + 9 := by
    conv_lhs => rw [show 7 = 6 + 1 by rfl, pow_succ]
    rw [b6, b1']
    linear_combination (12*x^9 + 13*x^8 + 13*x^7 + 16*x^6 + 18*x^5 + 12*x^4 + 5*x^3 + 22*x^2 + 19*x + 21) * hx + (-6*x^20 - 10*x^19 - 16*x^18 - 14*x^17 - 34*x^16 - 30*x^15 - 45*x^14 - 48*x^13 - 74*x^12 - 56*x^11 - 67*x^10 - 61*x^9 - 61*x^8 - 37*x^7 - 58*x^6 - 36*x^5 - 25*x^4 - 11*x^3 - 20*x^2 - 8*x - 8) * h23
  have b8 : (x^23)^8 = 13*x^10 + 9*x^9 + 10*x^8 + 21*x^7 + 11*x^6 + 6*x^5 + 11*x^4 + 6*x^3 + 18*x^2 + 22*x + 17 := by
    conv_lhs => rw [show 8 = 7 + 1 by rfl, pow_succ]
    rw [b7, b1']
    linear_combination (22*x^9 + 10*x^8 + 15*x^7 + 3*x^6 + 2*x^5 + 11*x^4 + 12*x^3 + 3*x^2 + 4*x) * hx + (-16*x^20 - 15*x^19 - 25*x^18 - 18*x^17 - 13*x^16 - 27*x^15 - 19*x^14 - 39*x^13 - 11*x^12 - 21*x^11 + 6*x^10 - 11*x^9 + 2*x^8 - 2*x^7 + 8*x^6 + 7*x^5 - 2*x^4 + 7*x^3 + 5*x^2 + 4*x + 2) * h23
  have b9 : (x^23)^9 = 14*x^10 + 12*x^9 + 5*x^8 + 22*x^7 + 13*x^6 + 16*x^5 + 17*x^4 + 5*x^3 + 11*x^2 + 16*x + 14 := by
    conv_lhs => rw [show 9 = 8 + 1 by rfl, pow_succ]
    rw [b8, b1']
    linear_combination (x^9 + 15*x^8 + 8*x^7 + 3*x^6 + 5*x^5 + 15*x^4 + 10*x^3 + 19*x^2 + 6*x + 19) * hx + (2*x^20 - 6*x^19 - 7*x^18 + 3*x^17 - 4*x^16 - 9*x^15 - 12*x^14 - 30*x^13 - 33*x^12 - 31*x^11 - 21*x^10 - 15*x^9 - 24*x^8 - 11*x^7 - 27*x^6 - 11*x^5 - 16*x^4 + 4*x^3 + 5*x^2 + 6*x - 7) * h23
  have b10 : (x^23)^10 = 8*x^10 + 8*x^9 + 12*x^8 + 15*x^7 + 17*x^6 + 4*x^5 + 20*x^4 + 16*x^3 + 5*x^2 + 2*x + 13 := by
    conv_lhs => rw [show 10 = 9 + 1 by rfl, pow_succ]
    rw [b9, b1']
    linear_combination (17*x^9 + 8*x^7 + x^6 + 4*x^5 + 15*x^4 + 9*x^3 + 3*x^2 + x + 11) * hx + (-11*x^20 - 3*x^19 - 10*x^18 + 2*x^17 + 2*x^16 - 11*x^15 + 2*x^14 - 12*x^13 + 5*x^12 + 5*x^10 + 10*x^8 + 14*x^7 + 6*x^6 + 9*x^5 - 6*x^4 + 7*x^3 + 12*x^2 + 9*x - 3) * h23
  have f1 : x^(23^1 : ℕ) = 5*x^10 + 9*x^9 + 8*x^8 + 22*x^7 + 2*x^6 + 11*x^5 + x^4 + 11*x^3 + 5*x^2 + 15*x + 7 := by rw [pow_one, b1']
  have f2 : x^(23^2 : ℕ) = 19*x^10 + 20*x^9 + 13*x^8 + 20*x^7 + 2*x^6 + 19*x^5 + 17*x^4 + 10*x^2 + 6*x + 19 := by
    conv_lhs => rw [show 2 = 1 + 1 by rfl, pow_succ]
    rw [pow_mul, f1, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (34*x^10 + 48*x^9 + 32*x^8 + 65*x^7 + 33*x^6 + 43*x^5 + 33*x^4 + 32*x^3 + 41*x^2 + 44*x + 49) * h23
  have f3 : x^(23^3 : ℕ) = 13*x^10 + 10*x^9 + 3*x^8 + 21*x^7 + 3*x^6 + 17*x^5 + 11*x^4 + 20*x^3 + 6*x^2 + 8*x + 15 := by
    conv_lhs => rw [show 3 = 2 + 1 by rfl, pow_succ]
    rw [pow_mul, f2, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b4, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (51*x^10 + 66*x^9 + 42*x^8 + 87*x^7 + 47*x^6 + 56*x^5 + 59*x^4 + 45*x^3 + 58*x^2 + 57*x + 65) * h23
  have f4 : x^(23^4 : ℕ) = 4*x^10 + 18*x^9 + 12*x^8 + 19*x^7 + 14*x^5 + 5*x^4 + 2*x^3 + 19*x^2 + 12*x + 7 := by
    conv_lhs => rw [show 4 = 3 + 1 by rfl, pow_succ]
    rw [pow_mul, f3, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (40*x^10 + 60*x^9 + 39*x^8 + 71*x^7 + 46*x^6 + 44*x^5 + 48*x^4 + 39*x^3 + 45*x^2 + 49*x + 63) * h23
  have f5 : x^(23^5 : ℕ) = 19*x^10 + 17*x^9 + 12*x^8 + 14*x^7 + 19*x^6 + 11*x^5 + 12*x^3 + 22*x^2 + 22*x + 22 := by
    conv_lhs => rw [show 5 = 4 + 1 by rfl, pow_succ]
    rw [pow_mul, f4, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b7, b8, b9, b10]
    rw [b1']
    linear_combination (39*x^10 + 53*x^9 + 34*x^8 + 73*x^7 + 35*x^6 + 60*x^5 + 42*x^4 + 38*x^3 + 58*x^2 + 52*x + 54) * h23
  have f6 : x^(23^6 : ℕ) = 5*x^10 + 11*x^9 + 20*x^8 + 21*x^7 + 6*x^6 + 2*x^5 + 5*x^4 + 16*x^3 + 14*x^2 + 13*x + 5 := by
    conv_lhs => rw [show 6 = 5 + 1 by rfl, pow_succ]
    rw [pow_mul, f5, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (58*x^10 + 64*x^9 + 62*x^8 + 98*x^7 + 68*x^6 + 65*x^5 + 72*x^4 + 64*x^3 + 65*x^2 + 64*x + 85) * h23
  have f7 : x^(23^7 : ℕ) = 5*x^10 + 16*x^8 + 16*x^7 + 6*x^6 + x^5 + 22*x^4 + 8*x^3 + 21*x^2 + 14*x + 18 := by
    conv_lhs => rw [show 7 = 6 + 1 by rfl, pow_succ]
    rw [pow_mul, f6, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (40*x^10 + 51*x^9 + 43*x^8 + 79*x^7 + 48*x^6 + 55*x^5 + 40*x^4 + 42*x^3 + 56*x^2 + 57*x + 61) * h23
  have f8 : x^(23^8 : ℕ) = 2*x^10 + 19*x^9 + 5*x^8 + 22*x^7 + 17*x^6 + 2*x^5 + 9*x^4 + 11*x^3 + 20*x^2 + 16*x + 1 := by
    conv_lhs => rw [show 8 = 7 + 1 by rfl, pow_succ]
    rw [pow_mul, f7, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7, b8, b10]
    rw [b1']
    linear_combination (29*x^10 + 43*x^9 + 39*x^8 + 67*x^7 + 36*x^6 + 51*x^5 + 28*x^4 + 43*x^3 + 51*x^2 + 48*x + 47) * h23
  have f9 : x^(23^9 : ℕ) = 22*x^10 + 22*x^9 + 12*x^8 + 22*x^7 + 6*x^6 + 12*x^5 + 13*x^3 + 18*x^2 + 6*x + 12 := by
    conv_lhs => rw [show 9 = 8 + 1 by rfl, pow_succ]
    rw [pow_mul, f8, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat, map_one]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (44*x^10 + 53*x^9 + 48*x^8 + 82*x^7 + 51*x^6 + 64*x^5 + 46*x^4 + 49*x^3 + 54*x^2 + 52*x + 61) * h23
  have f10 : x^(23^10 : ℕ) = 21*x^10 + 12*x^9 + 14*x^8 + 7*x^7 + 8*x^6 + 3*x^5 + 22*x^4 + 22*x^3 + 3*x^2 + 2*x + 7 := by
    conv_lhs => rw [show 10 = 9 + 1 by rfl, pow_succ]
    rw [pow_mul, f9, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (52*x^10 + 64*x^9 + 51*x^8 + 90*x^7 + 63*x^6 + 65*x^5 + 67*x^4 + 53*x^3 + 66*x^2 + 58*x + 78) * h23
  have f11 : x^(23^11 : ℕ) = x := by
    conv_lhs => rw [show 11 = 10 + 1 by rfl, pow_succ]
    rw [pow_mul, f10, ← frobenius_def]
    simp only [map_pow, map_add, map_mul, map_ofNat]
    rw [frobenius_def]
    simp only [b2, b3, b4, b5, b6, b7, b8, b9, b10]
    rw [b1']
    linear_combination (39*x^10 + 49*x^9 + 43*x^8 + 72*x^7 + 57*x^6 + 32*x^5 + 53*x^4 + 41*x^3 + 40*x^2 + 52*x + 62) * h23
  exact f11


theorem mapred {R : Type} [CommRing R] (φ : (ZMod 23)[X] →+* R) :
    φ red = 19*(φ X)^11 + 15*(φ X)^10 + 19*(φ X)^9 + 22*(φ X)^8 + 18*(φ X)^7 + 22*(φ X)^6 + 17*(φ X)^5 + 22*(φ X)^4 + 9*(φ X)^3 + 5*(φ X)^2 + 9*(φ X) + 14 := by
  unfold red
  simp only [map_add, map_mul, map_pow, map_ofNat]

theorem red_irreducible : Irreducible red := by
  have hd : 0 < red.natDegree := by rw [redDegree]; decide
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hd, redDegree,
      Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · let := AdjoinRoot.nontrivial red (natDegree_pos_iff_degree_pos.mp hd).ne'
    let : CharP (AdjoinRoot red) 23 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 23) (AdjoinRoot red)).injective 23
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, map_pow, sub_eq_zero]
    apply cycle
    have h : AdjoinRoot.mk red red = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl red)
    rw [mapred] at h
    exact h
  · intro m hm hn
    have h := ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hm).resolve_right hn
    rw [h, pow_one]
    exact coprime23

def generator : ℤ[X] := 4723920*X^11 - 5038848*X^10 - 37931328*X^9 + 25920*X^8 + 119959623*X^7 + 73638846*X^6 - 116153502*X^5 - 134353466*X^4 - 17137176*X^3 + 20696256*X^2 + 2681280*X - 1058400

theorem generator_degree : generator.natDegree = 11 := by
  unfold generator
  compute_degree!

theorem generator_primitive : generator.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r h
  have h4 := (C_dvd_iff_dvd_coeff _ _).mp h 4
  have h7 := (C_dvd_iff_dvd_coeff _ _).mp h 7
  have hc : IsCoprime (generator.coeff 4) (generator.coeff 7) := by
    refine ⟨80310835,89947257,?_⟩
    simp only [generator, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X]
    norm_num
  exact hc.isUnit_of_dvd' h4 h7

set_option maxHeartbeats 1000000 in
theorem generator_map : generator.map (Int.castRingHom (ZMod 23)) = red := by
  simp only [generator, red, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  linear_combination (205387*X^11 - 219081*X^10 - 1649189*X^9 + 1126*X^8 + 5215635*X^7 + 3201688*X^6 - 5050153*X^5 - 5841456*X^4 - 745095*X^3 + 899837*X^2 + 116577*X - 46018) * characteristic

theorem lift_primitive {f : ℤ[X]} (hp : f.IsPrimitive)
    (φ : ℤ →+* (ZMod 23)) (hd : (f.map φ).natDegree = f.natDegree)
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

theorem irreducible_integral : Irreducible generator := by
  apply lift_primitive generator_primitive (Int.castRingHom (ZMod 23))
  · rw [generator_map, redDegree, generator_degree]
  · rw [generator_map]
    exact red_irreducible

theorem irreducible_rational : Irreducible (generator.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast generator_primitive).mp irreducible_integral

open IntermediateField

theorem root_degree {E : Type*} [Field E] [Algebra ℚ E] (x : E)
    (h : 4723920*x^11 - 5038848*x^10 - 37931328*x^9 + 25920*x^8 + 119959623*x^7 + 73638846*x^6 - 116153502*x^5 - 134353466*x^4 - 17137176*x^3 + 20696256*x^2 + 2681280*x - 1058400 = 0) :
    IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ = 11 := by
  have hz : aeval x (generator.map (Int.castRingHom ℚ)) = 0 := by
    simpa [generator, map_ofNat] using h
  have hi := irreducible_rational
  have ha : IsAlgebraic ℚ x := ⟨_,hi.ne_zero,hz⟩
  refine ⟨ha.isIntegral, ?_⟩
  rw [IntermediateField.adjoin.finrank ha.isIntegral, ← minpoly.eq_of_irreducible hi hz,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective, generator_degree]

end
end PolarVolumes.PentagonDegree

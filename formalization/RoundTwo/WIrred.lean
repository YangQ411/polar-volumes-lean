import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-! Degree certificate for the ordinary area polynomial of W.
An irreducible factor of degree one or two over the field with seven elements
would divide X^49 - X. Two short Frobenius reductions and a Bézout identity
rule out a common root. The degree-preserving lift follows the proof in
Results.PentagonDegree, here with characteristic seven. -/

noncomputable section
namespace RoundTwo.WIrred
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def red : (ZMod 7)[X] := -(2*X^4) + 2*X^3 + 2*X^2 - 2*X - 3

theorem redDegree : red.natDegree = 4 := by
  unfold red
  compute_degree!

set_option maxHeartbeats 1200000 in
theorem no_small_root {R : Type} [CommRing R] [Nontrivial R] [CharP R 7] (x : R)
    (hx : -(2*x^4) + 2*x^3 + 2*x^2 - 2*x - 3 = 0) (hs : x^49 - x = 0) : False := by
  have h7 : (7 : R) = 0 := CharP.cast_eq_zero _ 7
  have r : x^7 = -(2*x^3) + 2*x^2 + 2*x - 3 := by
    linear_combination (3*x^3 + 3*x^2 - x - 1)*hx + (x^7 - 2*x^5 + 3*x^3 + x^2 - x)*h7
  have s : x^49 = -(3*x^3) + x^2 - x - 3 := by
    rw [show 49 = 7 * 7 by rfl, pow_mul, r, ← frobenius_def]
    simp only [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat]
    rw [frobenius_def, r]
    linear_combination (-x^5 + 2*x^4 + x^3 + x^2 + x - 1)*hx +
      (2*x^9 - 6*x^8 + 22*x^6 - 23*x^5 - 18*x^4 + 40*x^3 - 6*x^2 - 18*x + 9)*h7
  rw [s] at hs
  apply one_ne_zero (α := R)
  linear_combination (-(2*x^2) - x - 2)*hx + (-x^3 - x^2 + 2*x - 3)*hs -
    (x^6 - x^4 + 2*x^3 + x + 2)*h7

theorem red_irreducible : Irreducible red := by
  have hd : 0 < red.natDegree := by rw [redDegree]; decide
  have hu : ¬ IsUnit red := fun h => hd.ne' (natDegree_eq_zero_of_isUnit h)
  refine (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hd) hu).mpr ?_
  intro q _ hq hdiv
  rw [Finset.mem_Ioc, redDegree] at hq
  obtain ⟨p,hi,hp⟩ := exists_irreducible_of_natDegree_pos hq.1
  have hle := natDegree_le_of_dvd hp (ne_zero_of_natDegree_gt hq.1)
  have hpos := hi.natDegree_pos
  have hdvd : p.natDegree ∣ 2 := by
    rcases (show p.natDegree = 1 ∨ p.natDegree = 2 by omega) with h | h <;> simp [h]
  have h49 := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdvd
  rw [Nat.card_eq_fintype_card, ZMod.card] at h49
  let := AdjoinRoot.nontrivial p (natDegree_pos_iff_degree_pos.mp hpos).ne'
  let : CharP (AdjoinRoot p) 7 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 7) (AdjoinRoot p)).injective 7
  have hx := AdjoinRoot.mk_eq_zero.mpr (hp.trans hdiv)
  have hs := AdjoinRoot.mk_eq_zero.mpr h49
  simp only [red, map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat] at hx hs
  exact no_small_root (AdjoinRoot.mk p X) hx hs

def generator : ℤ[X] := 1024000*X^4 + 8294400*X^3 - 16956000*X^2 - 24485652*X - 1594323

theorem generator_degree : generator.natDegree = 4 := by
  unfold generator
  compute_degree!

theorem generator_primitive : generator.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r h
  have h4 := (C_dvd_iff_dvd_coeff _ _).mp h 4
  have h0 := (C_dvd_iff_dvd_coeff _ _).mp h 0
  have hc : IsCoprime (generator.coeff 4) (generator.coeff 0) := by
    refine ⟨511636,328613,?_⟩
    simp only [generator, coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X]
    norm_num
  exact hc.isUnit_of_dvd' h4 h0

theorem generator_map : generator.map (Int.castRingHom (ZMod 7)) = red := by
  have h7 : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
  simp only [generator, red, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  linear_combination (146286*X^4 + 1184914*X^3 - 2422286*X^2 - 3497950*X - 227760)*h7

theorem lift_primitive {f : ℤ[X]} (hp : f.IsPrimitive)
    (φ : ℤ →+* (ZMod 7)) (hd : (f.map φ).natDegree = f.natDegree)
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
  apply lift_primitive generator_primitive (Int.castRingHom (ZMod 7))
  · rw [generator_map, redDegree, generator_degree]
  · rw [generator_map]
    exact red_irreducible

theorem irreducible_rational : Irreducible (generator.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast generator_primitive).mp irreducible_integral

open IntermediateField

theorem root_degree (x : ℝ)
    (h : 1024000*x^4 + 8294400*x^3 - 16956000*x^2 - 24485652*x - 1594323 = 0) :
    IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ = 4 := by
  have hz : aeval x (generator.map (Int.castRingHom ℚ)) = 0 := by
    simpa [generator, map_ofNat] using h
  have hi := irreducible_rational
  have ha : IsAlgebraic ℚ x := ⟨_,hi.ne_zero,hz⟩
  refine ⟨ha.isIntegral, ?_⟩
  rw [IntermediateField.adjoin.finrank ha.isIntegral, ← minpoly.eq_of_irreducible hi hz,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective, generator_degree]

end RoundTwo.WIrred

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
/-! Degree and top coefficient of the derivative numerator, including constant numerators. -/
noncomputable section
namespace Strengthening.Line
open Polynomial

theorem euler_coeff (p : ℚ[X]) (j : ℕ) :
    (X * derivative p).coeff j = p.coeff j * j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem euler_degree (p : ℚ[X]) : (X * derivative p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [euler_coeff, coeff_eq_zero_of_natDegree_lt hj, zero_mul]

theorem Wronskian (D N : ℚ[X]) (hd : D ≠ 0) (hn : N ≠ 0) (h : N.natDegree < D.natDegree) :
    let W := D * derivative N - N * derivative D
    W ≠ 0 ∧ W.natDegree = D.natDegree + N.natDegree - 1 ∧
      W.leadingCoeff = ((N.natDegree : ℚ) - D.natDegree) * N.leadingCoeff * D.leadingCoeff := by
  intro W
  let m := D.natDegree + N.natDegree
  let b := ((N.natDegree : ℚ) - D.natDegree) * N.leadingCoeff * D.leadingCoeff
  have hb : b ≠ 0 := mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne)) (leadingCoeff_ne_zero.mpr hn))
    (leadingCoeff_ne_zero.mpr hd)
  have ew : X * W = D * (X * derivative N) - (X * derivative D) * N := by unfold W; ring
  have ht : (X * W).coeff m = b := by
    rw [ew,coeff_sub,coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree N),
      coeff_mul_add_eq_of_natDegree_le (euler_degree D) le_rfl,euler_coeff,euler_coeff]
    unfold b leadingCoeff
    ring
  have he : (X * W).natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (ne_of_eq_of_ne ht hb)
    rw [ew]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add_left (euler_degree N) _))
      (natDegree_mul_le.trans (Nat.add_le_add_right (euler_degree D) _)))
  have hw : W ≠ 0 := by
    intro e
    rw [e,mul_zero,coeff_zero] at ht
    exact hb ht.symm
  refine ⟨hw, ?_, ?_⟩
  · rw [natDegree_X_mul hw] at he
    exact (Nat.eq_sub_of_add_eq he)
  · change (X * W).coeff m = b at ht
    rw [← he, natDegree_X_mul hw, coeff_X_mul] at ht
    exact ht

end Strengthening.Line

import RoundTwo.CData
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Basic.Real.Basic

/-! # From a rational coefficient relation to the scalar field degree

Coefficient recovery is independent of the argument used for evaluation.
It applies even when some of the initial or final coefficients vanish.
-/

noncomputable section
namespace RoundTwo.Bound

open Polynomial IntermediateField

variable {B d : ℕ} {v : ℝ}

/-- Keep the coefficients rational until evaluation. -/
def relation (c : Fin (B+1) → ℚ) : Polynomial ℚ :=
  ∑ j, monomial j.val (c j)

theorem relation_coeff (c : Fin (B+1) → ℚ) (j : Fin (B+1)) :
    (relation c).coeff j.val = c j := by
  rw [relation, finsetSum_coeff, Finset.sum_eq_single j]
  · exact coeff_monomial_same _ _
  · intro i _ h
    exact coeff_monomial_of_ne _ (fun e => h (Fin.ext e.symm))
  · simp

theorem relation_ne_zero (c : Fin (B+1) → ℚ) (hc : ∃ j, c j ≠ 0) :
    relation c ≠ 0 := by
  obtain ⟨j,hj⟩ := hc
  intro h
  apply hj
  rw [← relation_coeff c j, h, coeff_zero]

theorem relation_degree (c : Fin (B+1) → ℚ) : (relation c).natDegree ≤ B := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

theorem relation_eval (c : Fin (B+1) → ℚ) (v : ℝ) :
    aeval v (relation c) = ∑ j, (c j : ℝ) * v^j.val := by
  simp [relation, aeval_monomial]

/-- All scalar conclusions, including finite-dimensionality of the simple
extension of ℚ inside ℝ. -/
def DegreeAtMost (d : ℕ) (v : ℝ) : Prop :=
  (∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ d ∧ aeval v p = 0 ∧
    minpoly ℚ v ∣ p) ∧
  IsAlgebraic ℚ v ∧ (minpoly ℚ v).natDegree ≤ d ∧
  FiniteDimensional ℚ ℚ⟮v⟯ ∧ Module.finrank ℚ ℚ⟮v⟯ ≤ d

abbrev Conclusion (n : ℕ) (v : ℝ) := DegreeAtMost (budget n) v

theorem arithmetic (c : Fin (d + 1) → ℚ) (hc : ∃ j, c j ≠ 0)
    (hv : (∑ j, (c j : ℝ) * v^j.val) = 0) : DegreeAtMost d v := by
  have hp := relation_ne_zero c hc
  have he : aeval v (relation c) = 0 := (relation_eval c v).trans hv
  have ha : IsAlgebraic ℚ v := ⟨relation c, hp, he⟩
  have hd := minpoly.dvd ℚ v he
  have hm := (natDegree_le_of_dvd hd hp).trans (relation_degree c)
  exact ⟨⟨relation c, hp, relation_degree c, he, hd⟩, ha, hm,
    IntermediateField.adjoin.finiteDimensional ha.isIntegral,
    (IntermediateField.adjoin.finrank ha.isIntegral).trans_le hm⟩

end RoundTwo.Bound

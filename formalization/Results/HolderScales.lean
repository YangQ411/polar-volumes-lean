import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
namespace PolarVolumes.Schauder
open Filter Topology Finset

def cost (q d : ℝ) (j : ℕ) := q ^ j * min 1 ((2:ℝ)^j*d)

lemma cost_cap (q D : ℝ) (h : 0 < q) (hD : 0 < D) (hd : (1-q)*D=1)
    (n : ℕ) (d : ℝ) : (∑ j ∈ range n, cost q d j) ≤ D := by
  induction n generalizing d with
  | zero => simpa using hD.le
  | succ n ih =>
    rw [sum_range_succ']
    have e (j : ℕ) : cost q d (j+1) = q * cost q (2*d) j := by
      simp only [cost,pow_succ]
      rw [mul_assoc ((2:ℝ)^j) 2 d]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum,show cost q d 0 = min 1 d by simp [cost]]
    linarith [min_le_left 1 d,mul_le_mul_of_nonneg_left (ih (2*d)) h.le]

theorem cost_sum (α q B C : ℝ) (hα : 0 < α) (hq : 0 < q)
    (he : q * (2:ℝ)^α = 1) (hb : 0 < B) (hc : 0 < C)
    (hB : 2*q*B = 1+B) (D : ℝ) (hD : 0 < D) (hdD : (1-q)*D=1) (hC : q*C = D+B)
    (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    (∑ j ∈ range n, cost q d j) ≤ C*(min 1 d)^α - B*min 1 d := by
  have hq1 : q < 1 := by
    have ht := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα
    nlinarith
  have hcb : 0 ≤ C - B := by nlinarith
  induction n generalizing d with
  | zero =>
    rcases hd.eq_or_lt with rfl|h
    · simp [Real.zero_rpow hα.ne']
    have h0 : 0 < min 1 d := lt_min zero_lt_one h
    have h1 := min_le_left 1 d
    have hh : α < 1 := by
      have a : 1 < 2*q := by nlinarith
      by_contra! hh
      have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hh
      rw [Real.rpow_one] at b
      nlinarith
    have a := Real.rpow_le_rpow_of_exponent_ge h0 h1 hh.le
    rw [Real.rpow_one] at a
    simp only [range_zero,sum_empty]
    nlinarith
  | succ n ih =>
    rw [sum_range_succ']
    have e (j : ℕ) : cost q d (j+1) = q * cost q (2*d) j := by
      simp only [cost,pow_succ]
      rw [mul_assoc ((2:ℝ)^j) 2 d]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum,show cost q d 0 = min 1 d by simp [cost]]
    by_cases h : 1 ≤ d
    · rw [min_eq_left h, Real.one_rpow]
      nlinarith [mul_le_mul_of_nonneg_left (cost_cap q D hq hD hdD n (2*d)) hq.le]
    · rw [min_eq_right (le_of_not_ge h)]
      have b := mul_le_mul_of_nonneg_left (ih (2*d) (by linarith)) hq.le
      by_cases c : 2*d ≤ 1
      · rw [min_eq_right c,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd] at b
        linarith [congrArg (fun t => t * C * d^α) he,congrArg (fun t => t*d) hB]
      · rw [min_eq_left (le_of_not_ge c),Real.one_rpow] at b
        have l : 1 ≤ (2*d)^α := Real.one_le_rpow (by linarith) hα.le
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd] at l
        have m : q ≤ d^α := by nlinarith [mul_le_mul_of_nonneg_left l hq.le, congrArg (fun t => t * d^α) he]
        nlinarith [mul_le_mul_of_nonneg_left (cost_cap q D hq hD hdD n (2*d)) hq.le]

#print axioms cost_sum
end PolarVolumes.Schauder

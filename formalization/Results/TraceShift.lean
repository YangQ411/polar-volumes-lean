import Results.InterpolationResidual
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace PolarVolumes.Residual
open Matrix
variable {ι n X : Type} [Fintype ι] [Fintype n] [DecidableEq ι]
  {N : Matrix ι n ℝ} {l m : ι → ℝ} {D J : Matrix n n ℝ} {B C L : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem shifted_column (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 < l i)
    (hs : ∀ i, Real.log (m i) - Real.log (l i) ≤ L)
    (hc : ∀ k i, |(D * Nᵀ) k i / m i| ≤ C) (k : n) (i : ι) :
    |(D * Nᵀ) k i / l i| ≤ C * Real.exp L := by
  have h : m i / l i ≤ Real.exp L := by
    rw [← Real.log_le_iff_le_exp (div_pos (hm i) (hl i)), Real.log_div (hm i).ne' (hl i).ne']
    exact hs i
  rw [show (D * Nᵀ) k i / l i = ((D * Nᵀ) k i / m i) * (m i / l i) by
    have := hm i
    field_simp, abs_mul, abs_of_pos (div_pos (hm i) (hl i))]
  exact mul_le_mul (hc k i) h (div_pos (hm i) (hl i)).le ((abs_nonneg _).trans (hc k i))

theorem trace_shifted (hm : ∀ i, 0 < m i) (hl : ∀ i, 0 < l i)
    (hs : ∀ i, Real.log (m i) - Real.log (l i) ≤ L)
    (hc : ∀ k i, |(D * Nᵀ) k i / m i| ≤ C)
    (hb : ∀ k j, |D k j * J j k| ≤ B) :
    ((M N l + J) * D).trace ≤
      (∑ k, ∑ i, C * Real.exp L * |N i k|) + ∑ _k : n, ∑ _j : n, B := by
  rw [Matrix.trace_mul_comm,Matrix.mul_add,Matrix.trace_add,M,← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  apply add_le_add
  · simp only [Matrix.trace, Matrix.diag_apply]
    apply Finset.sum_le_sum
    intro k _
    rw [Matrix.mul_apply]
    apply Finset.sum_le_sum
    intro i _
    rw [W,Matrix.mul_diagonal,← div_eq_mul_inv]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (shifted_column hm hl hs hc k i) (abs_nonneg _)
  · simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans (hb k j)

/-- A bounded displacement in the reference log-label coordinates controls the
preliminary trace. The constants in this estimate may depend on the solution. -/
theorem preliminary_trace {l m : X → ι → ℝ} {D H J : X → Matrix n n ℝ}
    (he : ∀ x, H x = M N (l x) + J x)
    (hm : ∀ x i, 0 < m x i) (hl : ∀ x i, 0 < l x i)
    (hs : ∀ x i, Real.log (m x i) - Real.log (l x i) ≤ L)
    (hc : ∀ x k i, |(D x * Nᵀ) k i / m x i| ≤ C)
    (hb : ∀ x k j, |D x k j * J x j k| ≤ B) :
    ∃ A : ℝ, ∀ x, ((H x) * D x).trace ≤ A := by
  refine ⟨(∑ k, ∑ i, C * Real.exp L * |N i k|) + ∑ _k : n, ∑ _j : n, B,fun x => ?_⟩
  rw [he x]
  exact trace_shifted (hm x) (hl x) (hs x) (hc x) (hb x)

#print axioms preliminary_trace
end PolarVolumes.Residual
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace PolarVolumes.Residual
open Matrix

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]
  (N : Matrix ι n ℝ) (l : ι → ℝ)

def W : Matrix ι ι ℝ := diagonal (fun i => (l i)⁻¹)
def M := Nᵀ * W l * N
def fit := (M N l)⁻¹ * (Nᵀ * W l)
def R := W l - W l * (N * fit N l)
def residual (v : ι → ℝ) (w : n → ℝ) := v - N *ᵥ w
def pairing (u v : ι → ℝ) := u ⬝ᵥ (W l *ᵥ v)
def energy (v : ι → ℝ) (w : n → ℝ) := ∑ i, (v i - (N *ᵥ w) i)^2 / l i

omit [DecidableEq n] in
theorem gram_pos (hN : Function.Injective N.mulVec) (hl : ∀ i, 0 < l i) :
    (M N l).PosDef := by
  have hw : (W l).PosDef := posDef_diagonal_iff.mpr fun i => inv_pos.mpr (hl i)
  simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hw.conjTranspose_mul_mul_same hN

theorem entry (hl : ∀ i, 0 < l i) (i j : ι) :
    R N l i j = ((if i = j then l i else 0) - (N * (M N l)⁻¹ * Nᵀ) i j) / (l i * l j) := by
  rw [R, Matrix.sub_apply, fit, ← Matrix.mul_assoc N, ← Matrix.mul_assoc (N * _),
    W, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  have hi := (hl i).ne'
  have hj := (hl j).ne'
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    field_simp
  · simp only [h, ite_false]
    field_simp
    ring

theorem fit_entry (k : n) (i : ι) :
    fit N l k i = ((M N l)⁻¹ * Nᵀ) k i / l i := by
  rw [fit, ← Matrix.mul_assoc, W, Matrix.mul_diagonal, div_eq_mul_inv]

theorem pairing_sum (u v : ι → ℝ) :
    pairing l u v = ∑ i, u i * v i / l i := by
  unfold pairing W dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, div_eq_mul_inv]
  ring

omit [DecidableEq n] in
theorem pairing_energy (v : ι → ℝ) (w : n → ℝ) :
    pairing l (residual N v w) (residual N v w) = energy N l v w := by
  simp only [pairing_sum, energy, residual, Pi.sub_apply, pow_two]

theorem pairing_nonneg (hl : ∀ i, 0 < l i) (v : ι → ℝ) :
    0 ≤ pairing l v v := by
  rw [pairing_sum]
  exact Finset.sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) (hl i).le

theorem projected (v : ι → ℝ) :
    R N l *ᵥ v = W l *ᵥ residual N v (fit N l *ᵥ v) := by
  rw [R, Matrix.sub_mulVec, residual, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem orthogonal (hN : Function.Injective N.mulVec) (hl : ∀ i, 0 < l i)
    (v : ι → ℝ) :
    Nᵀ *ᵥ (R N l *ᵥ v) = 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (gram_pos N l hN hl).isUnit
  rw [Matrix.mulVec_mulVec, R, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← M, fit, Matrix.mul_nonsing_inv_cancel_left _ _ h, sub_self, Matrix.zero_mulVec]

theorem pair_residual (hN : Function.Injective N.mulVec) (hl : ∀ i, 0 < l i)
    (u v : ι → ℝ) (w : n → ℝ) :
    pairing l (residual N u w) (residual N v (fit N l *ᵥ v)) = u ⬝ᵥ (R N l *ᵥ v) := by
  rw [pairing, ← projected, residual, sub_dotProduct]
  have hf := congrArg (fun z => w ⬝ᵥ z) (orthogonal N l hN hl v)
  change w ⬝ᵥ (Nᵀ *ᵥ (R N l *ᵥ v)) = w ⬝ᵥ 0 at hf
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    dotProduct_zero] at hf
  rw [hf, sub_zero]

theorem minimum (hN : Function.Injective N.mulVec) (hl : ∀ i, 0 < l i)
    (v : ι → ℝ) :
    energy N l v (fit N l *ᵥ v) = v ⬝ᵥ (R N l *ᵥ v) ∧
    ∀ w, v ⬝ᵥ (R N l *ᵥ v) ≤ energy N l v w := by
  constructor
  · rw [← pairing_energy, pair_residual N l hN hl]
  intro w
  have ap := pair_residual N l hN hl v v (fit N l *ᵥ v)
  have bp := pair_residual N l hN hl v v w
  have cp := pairing_nonneg l hl
    (residual N v w - residual N v (fit N l *ᵥ v))
  have eq : ∀ x y : ι → ℝ, pairing l (x-y) (x-y) =
      pairing l x x - 2 * pairing l x y + pairing l y y := by
    intro x y
    simp only [pairing_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, div_eq_mul_inv]
    ring
  rw [eq, ap, bp, pairing_energy] at cp
  linarith

theorem pairing_bound (hl : ∀ i, 0 < l i) (u v : ι → ℝ) :
    |pairing l u v| ≤ (pairing l u u + pairing l v v)/2 := by
  simp only [pairing_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_div, abs_of_pos (hl i), ← add_div, div_right_comm]
  apply div_le_div_of_nonneg_right _ (hl i).le
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u i + v i)],
    by nlinarith [sq_nonneg (u i - v i)]⟩

theorem mixed_bound (hN : Function.Injective N.mulVec) (hl : ∀ i, 0 < l i)
    (u v : ι → ℝ) (w z : n → ℝ) :
    |u ⬝ᵥ (R N l *ᵥ v)| ≤ (energy N l u w + energy N l v z)/2 := by
  rw [← pair_residual N l hN hl u v (fit N l *ᵥ u)]
  refine (pairing_bound l hl _ _).trans ?_
  rw [pairing_energy, pairing_energy, (minimum N l hN hl u).1, (minimum N l hN hl v).1]
  exact div_le_div_of_nonneg_right
    (add_le_add ((minimum N l hN hl u).2 w) ((minimum N l hN hl v).2 z)) (by norm_num)

theorem entry_bound (hN : Function.Injective N.mulVec) (hl : ∀ i, 0 < l i)
    (i j : ι) (w z : n → ℝ) :
    |R N l i j| ≤ (energy N l (Pi.single i 1) w + energy N l (Pi.single j 1) z)/2 := by
  have h := mixed_bound N l hN hl (Pi.single i 1) (Pi.single j 1) w z
  rw [Matrix.mulVec_single_one, single_one_dotProduct] at h
  exact h

#print axioms gram_pos
#print axioms entry
#print axioms fit_entry
#print axioms pairing_sum
#print axioms pairing_energy
#print axioms pairing_nonneg
#print axioms projected
#print axioms orthogonal
#print axioms pair_residual
#print axioms minimum
#print axioms pairing_bound
#print axioms mixed_bound
#print axioms entry_bound

end PolarVolumes.Residual


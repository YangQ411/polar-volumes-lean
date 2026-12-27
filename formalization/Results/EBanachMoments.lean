import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set Matrix
set_option maxHeartbeats 900000

/-- Solve all moment conditions through degree n with negative sample nodes. -/
theorem moments_finite (n : ℕ) (a : ℝ) :
    ∃ b c : Fin (n+1) → ℝ, (∀ j, b j ≤ -1) ∧
      ∀ k : ℕ, k ≤ n → ∑ j, c j * (b j)^k = if k = n then a else 0 := by
  let b : Fin (n+1) → ℝ := fun j => -(j.val:ℝ)-1
  let L : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun := fun c i => ∑ j, c j * (b j)^i.val
      map_add' := by intro x y;ext i;simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro x y;ext i;simp [Finset.mul_sum, mul_assoc] }
  have hb : Function.Injective b := by
    intro i j h
    apply Fin.ext
    simp only [b, sub_left_inj, neg_inj, Nat.cast_inj] at h
    exact h
  have hi : Function.Injective L := by
    intro c d he
    have h : L (c-d) = 0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_forall_pow_sum_mul_pow_eq_zero hb
      (v:=c-d) fun i => congrFun h i)
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp hi (fun k => if k.val = n then a else 0)
  refine ⟨b,c,fun j => ?_,fun k hk => congrFun hc ⟨k,Nat.lt_succ_of_le hk⟩⟩
  dsimp [b]
  linarith [Nat.cast_nonneg (α:=ℝ) j.val]

/-- Dilation preserves degree n and makes every earlier absolute moment small. -/
theorem moments_scaled (n : ℕ) (a : ℝ) :
    ∃ b c : Fin (n+1) → ℝ, (∀ j, b j ≤ -1) ∧
      (∀ k : ℕ, k ≤ n → ∑ j, c j * (b j)^k = if k = n then a else 0) ∧
      ∀ k : ℕ, k < n → ∑ j, |c j * (b j)^k| ≤ (1/2:ℝ)^n := by
  obtain ⟨b,c,hb,hc⟩ := moments_finite n a
  let M := ∑ j, |c j * (b j)^n|
  let R := max 1 (M / (1/2:ℝ)^n)
  have hr : 1 ≤ R := le_max_left _ _
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have hM : M ≤ (1/2:ℝ)^n * R := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (1/2:ℝ)^n)]
    exact le_max_right _ _
  have eq (k : ℕ) (j : Fin (n+1)) :
      (c j / R^n) * (R * b j)^k = (R^k / R^n) * (c j * b j^k) := by
    rw [mul_pow]
    ring
  refine ⟨fun j => R * b j,fun j => c j / R^n, ?_, ?_, ?_⟩
  · intro j
    exact (mul_le_mul_of_nonneg_left (hb j) hp.le).trans (by linarith)
  · intro k hk
    simp_rw [eq, ← Finset.mul_sum, hc k hk]
    split
    · subst k
      rw [div_self (by positivity),one_mul]
    · simp
  · intro k hk
    simp_rw [eq, abs_mul (R^k / R^n), abs_of_pos (by positivity : 0 < R^k / R^n),
      ← Finset.mul_sum]
    have hsmall : ∑ j, |c j * (b j)^k| ≤ M := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_mul,abs_pow,abs_pow]
      have hl : 1 ≤ |b j| := le_trans (by linarith [hb j]) (neg_le_abs _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hk.le) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hsmall.trans hM) (by positivity : 0 ≤ R^k / R^n)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc, mul_comm (R^k),
      mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hk) (by positivity)

#print axioms moments_scaled
end PolarVolumes.LocalLift.Seeley

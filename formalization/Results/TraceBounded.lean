import Results.TraceShift
import Results.TracePath

noncomputable section
namespace PolarVolumes.Gap.Trace
open Matrix Area Set Residual
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {N : Matrix ι I ℝ} {l : Plane → ι → ℝ} {D J : Plane → Matrix I I ℝ}
  {C P L W : ℝ} {φ ψ : Plane → ℝ}

theorem entries_bound (hN : Function.Injective N.mulVec)
    (hl : ∀ x i, 0 < l x i) (hp : ∀ x i, l x i ≤ P)
    (hc : ∀ x k i, |(D x * Nᵀ) k i / l x i| ≤ C) :
    ∃ B : ℝ, ∀ x k j, |D x k j| ≤ B := by
  let F := fit N (fun _ => 1)
  have he : F * N = 1 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      (gram_pos N (fun _ => 1) hN (fun _ => one_pos)).isUnit
    unfold F fit
    rw [Matrix.mul_assoc, ← M, Matrix.nonsing_inv_mul _ hu]
  obtain ⟨A,hA⟩ := (Set.finite_range (fun p : I × ι => |F p.1 p.2|)).bddAbove
  refine ⟨∑ _i : ι, C * P * |A|,?_⟩
  intro x k j
  have e : D x = (D x * Nᵀ) * Fᵀ := by
    rw [Matrix.mul_assoc,← Matrix.transpose_mul,he,Matrix.transpose_one,Matrix.mul_one]
  rw [e,Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, Matrix.transpose_apply]
  have hi := hc x k i
  rw [abs_div,abs_of_pos (hl x i)] at hi
  have h : |(D x * Nᵀ) k i| ≤ C * P := ((div_le_iff₀ (hl x i)).mp hi).trans
    (mul_le_mul_of_nonneg_left (hp x i) ((abs_nonneg _).trans (hc x k i)))
  have ha : |F j i| ≤ A := hA (mem_range_self (j,i))
  exact mul_le_mul h (ha.trans (le_abs_self A)) (abs_nonneg _) ((abs_nonneg _).trans h)

theorem bounded_trace (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hN : Function.Injective N.mulVec)
    (hl : ∀ x i, 0 < l x i) (hp : ∀ x i, l x i ≤ P)
    (hc : ∀ x k i, |(hm ψ x * Nᵀ) k i / l x i| ≤ C)
    (hL : 0 ≤ L) (hs : ∀ x y i, |Real.log (l x i) - Real.log (l y i)| ≤ L * ‖x - y‖)
    (a : Plane → Plane) (ha : ∀ x, ‖a x‖ ≤ W)
    (hj : ∀ x j k, |J x j k| ≤ W)
    (he : ∀ x, (hm φ x)⁻¹ = M N (l (x - a x)) + J x) :
    ∃ A : ℝ, ∀ x, lap φ ψ x ≤ A := by
  obtain ⟨B,hB⟩ := entries_bound hN hl hp hc
  have hb (x k j) : |hm ψ x k j * J x j k| ≤ B*W := by
    rw [abs_mul]
    exact mul_le_mul (hB x k j) (hj x j k) (abs_nonneg _) ((abs_nonneg _).trans (hB x k j))
  have hd (x i) : Real.log (l x i) - Real.log (l (x-a x) i) ≤ L*W := by
    refine (le_abs_self _).trans ((hs x (x-a x) i).trans ?_)
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_left (ha x) hL
  obtain ⟨A,hA⟩ := preliminary_trace (H:=fun x => (hm φ x)⁻¹)
    (l:=fun x => l (x-a x)) he hl (fun _ => hl _) hd hc hb
  exact ⟨A,fun x => (lap_eq_trace hφ hψ x).trans_le (hA x)⟩

#print axioms bounded_trace
end PolarVolumes.Gap.Trace
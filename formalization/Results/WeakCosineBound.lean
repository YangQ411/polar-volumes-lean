import Results.WeakCosineJet

noncomputable section
namespace PolarVolumes.Linearization.Cosine
open Filter Finset Set
open scoped Topology RealInnerProductSpace

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (T : V →ₗ[ℝ] V) (j : V →ₗ[ℝ] H) (u : V)
variable {C R s : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : ∀ n : ℕ, ‖j (T^[n] u)‖ ≤ C * R^n * ((2*n).factorial : ℝ))

lemma energy_zero (N : ℕ) : energy T j u N 0 = ‖j u‖^2 := by
  have e : cosine T u N 0 = u := by
    induction N with
    | zero => simp [cosine,coeff,term]
    | succ N ih =>
      unfold cosine at *
      rw [Finset.sum_range_succ _ (N+1),ih]
      simp [coeff]
  have f : velocity T u N 0 = 0 := by simp [velocity,coeff]
  rw [energy,e,f,map_zero,map_zero,inner_zero_right,add_zero,real_inner_self_eq_norm_sq]

include hC hR hb in
lemma cosine_bound (N : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s) (hs : R*s^2 < 1) :
    ‖j (cosine T u N r)‖ ≤ C * (1-R*s^2)⁻¹ := by
  have hs0 := hr.1.trans hr.2
  have hr0 := hr.1
  have hnn : 0 ≤ R*s^2 := by positivity
  rw [cosine,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1), C*(R*s^2)^n := by
      apply Finset.sum_le_sum
      intro n _
      rw [map_smul,norm_smul,term_norm,Real.norm_of_nonneg (show 0 ≤ coeff (2*n) r by
        unfold coeff; positivity)]
      apply (mul_le_mul_of_nonneg_left (hb n) (by unfold coeff; positivity)).trans
      rw [coeff]
      apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hr.1 hr.2 (2*n)) (by positivity)) (by positivity)).trans
      have hn : 0 < ((2*n).factorial : ℝ) := by positivity
      rw [div_mul_eq_mul_div, ← mul_assoc _ (C * R^n), mul_div_cancel_right₀ _ hn.ne']
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have a := hasSum_geometric_of_lt_one hnn hs
      rw [← a.tsum_eq]
      exact a.summable.sum_le_tsum _ (fun _ _ => by positivity)

include hC hR hb in
lemma error_bound (N : ℕ) {r : ℝ} (hr : r ∈ Icc 0 s) :
    ‖j (error T u N r)‖ ≤ C * R * s * (2 * (N:ℝ)+2) * (R*s^2)^N := by
  have hs0 := hr.1.trans hr.2
  have hr0 := hr.1
  have e : ‖j (T (term T u N))‖ = ‖j (T^[N+1] u)‖ := by
    rw [← term_norm,term_succ,map_neg,norm_neg]
  rw [error,map_smul,norm_smul,e,Real.norm_of_nonneg (show 0 ≤ coeff (2*N+1) r by
    unfold coeff; positivity)]
  apply (mul_le_mul_of_nonneg_left (hb (N+1)) (by unfold coeff; positivity)).trans
  rw [coeff]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hr.1 hr.2 (2*N+1)) (by positivity)) (by positivity)).trans
  rw [show 2*(N+1)=2*N+1+1 by omega,Nat.factorial_succ (2*N+1),Nat.cast_mul]
  have hn : 0 < ((2*N+1).factorial : ℝ) := by positivity
  apply le_of_eq
  field_simp
  push_cast
  ring

#print axioms cosine_bound
#print axioms error_bound
end PolarVolumes.Linearization.Cosine

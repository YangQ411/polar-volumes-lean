import Results.WeakCosineBound

noncomputable section
namespace PolarVolumes.Linearization.Cosine
open Filter Finset Set
open scoped Topology RealInnerProductSpace

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (T : V →ₗ[ℝ] V) (j : V →ₗ[ℝ] H) (u : V)
variable {C R s : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : ∀ n : ℕ, ‖j (T^[n] u)‖ ≤ C * R^n * ((2*n).factorial : ℝ))

include hC hR hb in
theorem cosine_upper
    (hs : 0 < s) (hr : R*s^2 < 1)
    (hsym : ∀ x y, ⟪j (T x),j y⟫ = ⟪j x,j (T y)⟫)
    (hpos : ∀ x, 0 ≤ ⟪j (T x),j x⟫) (N : ℕ) :
    ‖j (cosine T u N s)‖^2 ≤ ‖j u‖^2 +
      (2 * (C * (1-R*s^2)⁻¹) * (C * R * s) * s) *
      ((2 * (N:ℝ)+2) * (R*s^2)^N) := by
  have h := energy_deriv T j u hsym N
  obtain ⟨r,hri,he⟩ := exists_hasDerivAt_eq_slope (energy T j u N)
    (fun t => 2 * ⟪j (cosine T u N t),j (error T u N t)⟫) hs
    (show Continuous _ from continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)).continuousOn
    (fun t _ => h t)
  rw [sub_zero,eq_div_iff hs.ne',energy_zero] at he
  have h₁ := cosine_bound T j u hC hR hb N (Ioo_subset_Icc_self hri) hr
  have h₂ := error_bound T j u hC hR hb N (Ioo_subset_Icc_self hri)
  have h₃ := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)))
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)) hs.le
  have h₅ : ‖j (cosine T u N s)‖^2 ≤ energy T j u N s := by
    rw [energy,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (hpos _)
  linarith only [h₄,he,h₅]

include hC hR hb in
theorem cosine_contract
    (hs : 0 < s) (hr : R*s^2 < 1)
    (hsym : ∀ x y, ⟪j (T x),j y⟫ = ⟪j x,j (T y)⟫)
    (hpos : ∀ x, 0 ≤ ⟪j (T x),j x⟫)
    {z K : ℝ} (hK : 0 ≤ K)
    (h : ∀ N : ℕ, z ≤ K * ‖j (cosine T u (N+1) s)‖^2) :
    z ≤ K * ‖j u‖^2 := by
  have hnn : 0 ≤ R*s^2 := by positivity
  have ht : Tendsto (fun N : ℕ => (2 * (N:ℝ)+2) * (R*s^2)^N) atTop (𝓝 0) := by
    have ha := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hnn hr).const_mul (2:ℝ)
    have ha' := (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hr).const_mul (2:ℝ)
    simpa only [pow_one,mul_zero,add_zero,add_mul,mul_assoc] using ha.add ha'
  have hl := ((ht.const_mul (2 * (C * (1-R*s^2)⁻¹) * (C * R * s) * s)).const_add (‖j u‖^2)).const_mul K
  rw [mul_zero,add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact (h k).trans (mul_le_mul_of_nonneg_left
    (cosine_upper T j u hC hR hb hs hr hsym hpos _) hK)

#print axioms cosine_contract
end PolarVolumes.Linearization.Cosine

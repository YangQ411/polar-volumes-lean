import RoundTwo.CommonEuler

/-! # Common divisors and the reduced pair for every rational configuration -/

noncomputable section
namespace RoundTwo.Common
open MvPolynomial Cyclic Finset
local notation "R" => MvPolynomial (Fin 3) ℚ

variable {n : ℕ} (P : CData n)

theorem strip_coprime {e : ℕ} {A : R} (he : P.N = X 2 ^ e * A) (ha : ¬ X 2 ∣ A) :
    IsRelPrime (stripped P A 0) (stripped P A 1) := by
  intro H hx hy
  have hX : H ∣ P.F 0 := by
    rw [strip_F P he (by decide : (2 : Fin 3) ≠ 0)]
    exact dvd_mul_of_dvd_right hx _
  have hY : H ∣ P.F 1 := by
    rw [strip_F P he (by decide : (2 : Fin 3) ≠ 1)]
    exact dvd_mul_of_dvd_right hy _
  obtain ⟨b,hb,h,_⟩ := global_power P hX hY
  by_cases h0 : H.totalDegree = 0
  · rw [h,h0,pow_zero,mul_one]
    exact (isUnit_iff_ne_zero.mpr hb).map C
  have hd : X 2 ∣ H := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ h0) _
  exact (strip_avoids P he ha ⟨hd.trans hx,hd.trans hy⟩).elim

/-- The residual pair has no common nonunit. The exponent here is
also the exact exponent of Z in the numerator. -/
theorem reduce_pair {e : ℕ} {A : R} (he : P.N = X 2 ^ e * A) (ha : ¬ X 2 ∣ A) :
    Reduced P e (stripped P A 0) (stripped P A 1) := by
  have hl := N_order P e ⟨A,he⟩
  have ht : e < P.m := by have := P.hn; unfold CData.m; omega
  have hX := strip_F P he (by decide : (2 : Fin 3) ≠ 0)
  have hY := strip_F P he (by decide : (2 : Fin 3) ≠ 1)
  have hg := homogeneous_F P 0
  have hh := homogeneous_F P 1
  obtain ⟨hx,hy⟩ := critical_ne P
  rw [hX] at hg hx
  rw [hY] at hh hy
  have hz : (X 2 : R) ^ e ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  exact ⟨by omega, hX, hY,
    Rank.cofactor_homogeneous (isHomogeneous_X_pow _ _) hz hg ht.le,
    Rank.cofactor_homogeneous (isHomogeneous_X_pow _ _) hz hh ht.le,
    right_ne_zero_of_mul hx, right_ne_zero_of_mul hy,
    strip_coprime P he ha, Nat.sub_pos_of_lt ht⟩

/-- All common divisors are scalar powers of Z of degree at most two,
and the exact common exponent is in fact at most one. -/
theorem R8b_COMMON :
    (∀ H : R, H ∣ P.F 0 → H ∣ P.F 1 →
      ∃ b : ℚ, b ≠ 0 ∧ H = C b * X 2 ^ H.totalDegree ∧ H.totalDegree ≤ 2) ∧
    ∃ e G H, Reduced P e G H ∧ e ≤ 1 := by
  obtain ⟨e,A,he,ha,hl⟩ := split_N P
  exact ⟨fun _ => global_power P, e, _, _, reduce_pair P he ha, hl⟩

end RoundTwo.Common

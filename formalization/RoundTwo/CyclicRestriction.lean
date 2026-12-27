import RoundTwo.Cyclic

/-! # Apex independence and restriction to a supporting line -/

noncomputable section
namespace RoundTwo.Cyclic

open MvPolynomial Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι)

theorem rotate_ne (n : ℕ) (i : Fin (n + 3)) : finRotate (n + 3) i ≠ i := by
  intro e
  have h := congrArg Fin.val e
  rw [coe_finRotate] at h
  split at h
  · subst i
    simp at h
  · omega

theorem rotate_neighbors_ne (n : ℕ) (i : Fin (n + 3)) :
    (finRotate (n + 3)).symm i ≠ finRotate (n + 3) i := by
  intro e
  have h := congrArg Fin.val ((finRotate (n + 3)).symm_apply_eq.mp e)
  rw [coe_finRotate, coe_finRotate] at h
  split at h
  · rename_i h₁
    have he := congrArg Fin.val h₁
    rw [coe_finRotate, Fin.val_last] at he
    split at he <;> omega
  · split at h
    · subst i
      simp at h
    · omega

theorem tri_repeat (u v : R × R) : tri u u v = 0 ∧ tri u v u = 0 ∧ tri v u u = 0 := by
  unfold tri det
  constructor
  · ring
  constructor <;> ring

variable [Algebra ℚ R]

theorem apex_independent (p : ι) (hσ : ∀ i, σ i ≠ i) : Nh σ a o = Nh σ a p := by
  have h := (cyclic_hom σ a o hσ).trans (cyclic_hom σ a p hσ).symm
  apply (X_mul_cancel_left_iff (i := (2 : Fin 3))).mp
  have he := congrArg (C (half R) * ·) h
  simpa only [← mul_assoc, mul_comm (C (half R)) 2, two_C_half, one_mul] using he

def lineCoeff (i : ι) : R := half R * tri (a (σ.symm i)) (a i) (a (σ i))

omit [Fintype ι] [DecidableEq ι] in
theorem lineCoeff_ne (i : ι) (ht : tri (a (σ.symm i)) (a i) (a (σ i)) ≠ 0) :
    lineCoeff σ a i ≠ 0 := by
  intro h
  apply ht
  have he := congrArg (2 * ·) h
  simpa only [lineCoeff, ← mul_assoc, two_half, one_mul, mul_zero] using he

/-- Exact polynomial congruence, including the empty product at three sides. -/
theorem restriction_dvd (i : ι) (hσ : ∀ j, σ j ≠ j) :
    L (a i) ∣ Nh σ a o - C (lineCoeff σ a i) *
      ∏ k ∈ (omitPair i (σ i)).erase (σ.symm i), L (a k) := by
  rw [apex_independent σ a o (σ.symm i) hσ, Nh, ← add_sum_erase _ _ (mem_univ i),
    mul_add]
  have main : C (half R) * triangleTerm a (σ.symm i) i (σ i) =
      C (lineCoeff σ a i) * ∏ k ∈ (omitPair i (σ i)).erase (σ.symm i), L (a k) := by
    rw [lineCoeff, map_mul, mul_assoc, triangleTerm]
  rw [main, add_sub_cancel_left]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro j hj
  by_cases he : i = σ j
  · have h : σ.symm i = j := σ.symm_apply_eq.mpr he
    rw [h, triangleTerm, (tri_repeat _ _).1, map_zero, zero_mul]
    exact dvd_zero _
  have hp : i ≠ σ.symm i := fun e => hσ i (σ.eq_symm_apply.mp e)
  unfold triangleTerm
  apply dvd_mul_of_dvd_right
  apply dvd_prod_of_mem (fun k => L (a k)) (a := i)
  exact mem_erase.mpr ⟨hp, mem_erase.mpr ⟨he, mem_erase.mpr
    ⟨(mem_erase.mp hj).1.symm, mem_univ _⟩⟩⟩

/-- Works for arbitrary test rings and polynomial substitutions, including the
canonical projection to the quotient by the indicated linear form. -/
theorem restriction (i : ι) (hσ : ∀ j, σ j ≠ j) {S : Type*} [CommRing S]
    (φ : MvPolynomial (Fin 3) R →+* S) (hi : φ (L (a i)) = 0) :
    φ (Nh σ a o) = φ (C (lineCoeff σ a i)) *
      ∏ k ∈ (omitPair i (σ i)).erase (σ.symm i), φ (L (a k)) := by
  obtain ⟨q, h⟩ := restriction_dvd σ a o i hσ
  apply sub_eq_zero.mp
  simpa only [map_sub, map_mul, map_prod, hi, zero_mul] using congrArg φ h

end RoundTwo.Cyclic

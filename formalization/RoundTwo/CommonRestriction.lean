import RoundTwo.CData
import RoundTwo.CommonLine
import RoundTwo.Pairs

/-! # Exact restriction of the critical forms and elimination of finite factors -/

noncomputable section
namespace RoundTwo.Common
open MvPolynomial Cyclic Finset
local notation "R" => MvPolynomial (Fin 3) ℚ

variable {n : ℕ} (P : CData n)

abbrev others (i : Fin n) := (univ.erase i)
abbrev far (i : Fin n) := (omitPair i (P.σ i)).erase (P.σ.symm i)
abbrev restrictAt (i : Fin n) := line (P.a i)
abbrev factor (i j : Fin n) := restrictAt P i (P.L j)

theorem rows_ne {i j : Fin n} (h : i ≠ j) : P.a i ≠ P.a j := by
  intro e
  by_cases hj : P.σ i = j
  · have hd : 0 < det (P.a i) (P.a (P.σ i)) := P.adj i
    rw [hj, e] at hd
    simp [det, mul_comm] at hd
  · have ht := P.tri i j _ h (P.ne i) hj
    rw [e, (tri_repeat _ _).1] at ht
    exact ht rfl

theorem factor_ne {i j : Fin n} (h : i ≠ j) : factor P i j ≠ 0 := by
  rw [factor, restrictAt, CData.L, line_L]
  exact sub_ne_zero.mpr (dot_inj.ne (rows_ne P h))

theorem factor_prime {i j : Fin n} (h : i ≠ j) : Prime (factor P i j) :=
  prime_linear (line_hom _ (homogeneous_L _)) (factor_ne P h)

theorem numerator (i : Fin n) :
    restrictAt P i P.N =
      C (lineCoeff P.σ P.a i) * ∏ j ∈ far P i, factor P i j := by
  have h := restriction P.σ P.a P.apex i P.ne (restrictAt P i) (line_self _)
  rw [show restrictAt P i (C (lineCoeff P.σ P.a i)) = _ from line_C _ _] at h
  exact h

theorem far_subset (i : Fin n) : far P i ⊆ others i := by
  intro j hj
  exact (mem_erase.mp (mem_erase.mp hj).2).2

theorem product_ne (i : Fin n) {s : Finset (Fin n)} (hs : s ⊆ others i) :
    ∏ j ∈ s, factor P i j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact factor_ne P (mem_erase.mp (hs hj)).1.symm

theorem numerator_ne (i : Fin n) : restrictAt P i P.N ≠ 0 := by
  rw [numerator]
  exact mul_ne_zero (C_ne_zero.mpr (P.coeff _)) (product_ne P i (far_subset P i))

theorem F_line (i : Fin n) (j : Fin 3) :
    restrictAt P i (P.F j) = -(restrictAt P i P.N) *
      (restrictAt P i (pderiv j (P.L i)) * ∏ k ∈ others i, factor P i k) := by
  have hd : P.D = P.L i * ∏ k ∈ others i, P.L k :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  change restrictAt P i (P.D * pderiv j P.N - P.N * pderiv j P.D) = _
  rw [hd, pderiv_mul]
  simp only [map_mul, map_prod, map_sub, map_add, show restrictAt P i (P.L i) = 0 from line_self _,
    zero_mul, add_zero, zero_sub, neg_mul]

theorem F_line_unit (i : Fin n) (j : Fin 3)
    (hu : IsUnit (restrictAt P i (pderiv j (P.L i)))) :
    restrictAt P i (P.F j) ≠ 0 := by
  rw [F_line]
  exact mul_ne_zero (neg_ne_zero.mpr (numerator_ne P i))
    (mul_ne_zero hu.ne_zero (product_ne P i (Finset.Subset.refl _)))

theorem unit_x (i : Fin n) (h : (P.a i).1 ≠ 0) :
    IsUnit (restrictAt P i (pderiv 0 (P.L i))) := by
  simpa [restrictAt, CData.L, L, pderiv_X] using
    ((isUnit_iff_ne_zero.mpr h).map (C : ℚ →+* R)).neg

theorem unit_y (i : Fin n) (h : (P.a i).2 ≠ 0) :
    IsUnit (restrictAt P i (pderiv 1 (P.L i))) := by
  simpa [restrictAt, CData.L, L, pderiv_X] using
    ((isUnit_iff_ne_zero.mpr h).map (C : ℚ →+* R)).neg

theorem transverse (i : Fin n) :
    ∃ j : Fin 3, (j = 0 ∨ j = 1) ∧ IsUnit (restrictAt P i (pderiv j (P.L i))) := by
  by_cases h : (P.a i).1 = 0
  · exact ⟨1, .inr rfl, unit_y P i (fun e => P.nz i (Prod.ext h e))⟩
  exact ⟨0, .inl rfl, unit_x P i h⟩

theorem critical_ne : P.F 0 ≠ 0 ∧ P.F 1 ≠ 0 := by
  let i := P.apex
  have ha : 0 < det (P.a i) (P.a (P.σ i)) := P.adj i
  constructor
  · intro e
    have h (j : Fin n) : (P.a j).1 = 0 := by
      by_contra hj
      exact F_line_unit P j 0 (unit_x P j hj) (by rw [e, map_zero])
    simp [det, h] at ha
  · intro e
    have h (j : Fin n) : (P.a j).2 = 0 := by
      by_contra hj
      exact F_line_unit P j 1 (unit_y P j hj) (by rw [e, map_zero])
    simp [det, h] at ha

/-- A divisor avoiding the finite factors can receive at most one copy of
the infinity coordinate from any subproduct of the other lines. -/
theorem transfer (i : Fin n) {s : Finset (Fin n)} (hs : s ⊆ others i)
    {H Q : R} (avoid : ∀ j, i ≠ j → ¬ P.Parallel i j → ¬ factor P i j ∣ H)
    (hd : H ∣ (∏ j ∈ s, factor P i j) * Q) :
    H ∣ dotForm (P.a i) * Q := by
  have aux (t : Finset (Fin n)) (ht : t ⊆ s)
      (ht' : ∀ j ∈ t, ¬ P.Parallel i j) : IsRelPrime H (∏ j ∈ t, factor P i j) := by
    apply IsRelPrime.prod_right
    intro j hj
    have hij := (mem_erase.mp (hs (ht hj))).1.symm
    exact ((factor_prime P hij).irreducible.isRelPrime_iff_not_dvd.mpr
      (avoid _ hij (ht' _ hj))).symm
  by_cases h : ∃ j ∈ s, P.Parallel i j
  · obtain ⟨j,hj,hp⟩ := h
    have hij := (mem_erase.mp (hs hj)).1.symm
    have he : factor P i j ∣ dotForm (P.a i) := by
      rw [factor, restrictAt, CData.L, line_L]
      exact (linear_multiple (P.nz i) hp).resolve_right (rows_ne P hij)
    have hc := aux (s.erase j) (erase_subset _ _) (by
      intro k hk hq
      obtain ⟨hne,hk'⟩ := mem_erase.mp hk
      exact hne (Pairs.unique_parallel P.nz P.tri (mem_erase.mp (hs hk')).1.symm hij hq hp))
    rw [← mul_prod_erase _ _ hj, mul_comm (factor P i j), mul_assoc] at hd
    exact (hc.dvd_of_dvd_mul_left hd).trans (mul_dvd_mul he (dvd_refl _))
  push Not at h
  exact dvd_mul_of_dvd_right ((aux s (Finset.Subset.refl s) h).dvd_of_dvd_mul_left hd) _

end RoundTwo.Common

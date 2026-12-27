import RoundTwo.CommonRestriction
import RoundTwo.Nodes
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Global classification of common divisors, without a grading assumption -/

noncomputable section
namespace RoundTwo.Common
open MvPolynomial Cyclic Finset
local notation "R" => MvPolynomial (Fin 3) ℚ

variable {n : ℕ} (P : CData n)

theorem homogeneous_F (j : Fin 3) : (P.F j).IsHomogeneous P.m := by
  simpa only [Fintype.card_fin] using homogeneous_Fh P.σ P.a P.apex j
    (by rw [Fintype.card_fin]; exact P.hn)

theorem eval_restrict (i : Fin n) {x : Fin 3 → ℚ} (hi : eval x (P.L i) = 0) (H : R) :
    eval x (restrictAt P i H) = eval x H := line_eval _ x hi H

variable {H : R} (hX : H ∣ P.F 0) (hY : H ∣ P.F 1)
include hX hY

theorem finite_avoid (i j : Fin n) (hij : i ≠ j) (hdet : ¬ P.Parallel i j) :
    ¬ factor P i j ∣ restrictAt P i H := by
  obtain ⟨x,_,hi,hj,hH⟩ := Nodes.finite_exists P i j hij hdet H hX hY
  rintro ⟨q,hq⟩
  apply hH
  have h := congrArg (eval x) hq
  rw [factor, map_mul, eval_restrict P i hi, eval_restrict P i hi, hj, zero_mul] at h
  exact h

theorem common_line (i : Fin n) :
    restrictAt P i H ∣ dotForm (P.a i) ^ 2 ∧
    (restrictAt P i H).totalDegree = H.totalDegree := by
  obtain ⟨j,hj,hu⟩ := transverse P i
  have hd : H ∣ P.F j := by rcases hj with rfl|rfl <;> assumption
  refine ⟨?_, line_degree_dvd _ (homogeneous_F P j) (F_line_unit P i j hu) hd⟩
  have h := map_dvd (restrictAt P i) hd
  rw [F_line, numerator, ← neg_mul, mul_mul_mul_comm] at h
  have hc : IsUnit (C (lineCoeff P.σ P.a i) : R) :=
    (isUnit_iff_ne_zero.mpr (P.coeff _)).map C
  have h₁ := transfer P i (far_subset P i) (finite_avoid P hX hY i)
    ((hc.neg.mul hu).dvd_mul_left.mp h)
  rw [mul_comm] at h₁
  rw [sq]
  exact transfer P i (Finset.Subset.refl _) (finite_avoid P hX hY i) h₁

theorem common_power (i : Fin n) :
    ∃ b : ℚ, b ≠ 0 ∧ restrictAt P i H = C b * dotForm (P.a i) ^ H.totalDegree ∧
      H.totalDegree ≤ 2 := by
  obtain ⟨hd,hdeg⟩ := common_line P hX hY i
  have hp := prime_linear (dot_hom _) (dot_ne (P.nz i))
  obtain ⟨e,he,ha⟩ := (dvd_prime_pow hp 2).mp hd
  obtain ⟨u,hu⟩ := ha.symm
  obtain ⟨b,hb,hbu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hbu, mul_comm] at hu
  have hn : C b * dotForm (P.a i) ^ e ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hb.ne_zero) (pow_ne_zero _ hp.ne_zero)
  have hhom := (((dot_hom (P.a i)).pow e).C_mul b).totalDegree hn
  rw [one_mul, hu, hdeg] at hhom
  rw [hhom]
  exact ⟨b, hb.ne_zero,hu.symm,he⟩

omit hX hY in
theorem propagate (b : Fin n → ℚ) (hb : ∀ i, b i = b (P.σ i)) :
    ∀ i, b i = b P.apex := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    rintro ⟨k,hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : k < n := by omega
      have ht := hb ⟨k,h.trans_le n.le_succ⟩
      rw [CData.σ, finRotate_of_lt h] at ht
      exact ht.symm.trans (ih (by omega))

theorem global_power : ∃ b : ℚ, b ≠ 0 ∧ H = C b * X 2 ^ H.totalDegree ∧
    H.totalDegree ≤ 2 := by
  choose b hb he hd using common_power P hX hY
  have val (i : Fin n) (x : Fin 3 → ℚ) (hz : x 2 = 1) (hi : eval x (P.L i) = 0) :
      eval x H = b i := by
    have h := eval_restrict P i hi (X 2)
    rw [restrictAt, line_Z, eval_X, hz] at h
    rw [← eval_restrict P i hi H, he i, map_mul, eval_C, map_pow, h, one_pow, mul_one]
  have hb' := propagate P b (by
    intro i
    obtain ⟨x,hz,hi,hj,_⟩ := Nodes.finite_exists P i (P.σ i) (P.ne i).symm (P.adj i).ne' H hX hY
    exact (val i x hz hi).symm.trans (val _ x hz hj))
  refine ⟨b P.apex,hb _,?_,hd P.apex⟩
  have dvd : P.D ∣ H - C (b P.apex) * X 2 ^ H.totalDegree := by
    apply Fintype.prod_dvd_of_isRelPrime (s := P.L)
    · intro i j hij
      exact (prime_L _).irreducible.isRelPrime_iff_not_dvd.mpr
        (fun he' => factor_ne P hij ((line_ker _ _).mpr he'))
    · intro i
      apply (line_ker (P.a i) _).mp
      rw [map_sub,map_mul,map_pow,line_C,line_Z,← hb' i]
      exact sub_eq_zero.mpr (he i)
  by_contra h
  have low := totalDegree_le_of_dvd_of_isDomain dvd (sub_ne_zero.mpr h)
  rw [CData.D, degree_Dh, Fintype.card_fin] at low
  have l := low.trans ((totalDegree_sub _ _).trans (max_le le_rfl
    (isHomogeneous_C_mul_X_pow _ _ _).totalDegree_le))
  exact (not_lt_of_ge l) ((hd P.apex).trans_lt P.hn)

end RoundTwo.Common

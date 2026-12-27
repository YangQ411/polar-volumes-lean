import RoundTwo.CommonGlobal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # The exact common exponent at infinity -/

noncomputable section
namespace RoundTwo.Common
open MvPolynomial Cyclic Finset
local notation "R" => MvPolynomial (Fin 3) ℚ

variable {n : ℕ} (P : CData n)

theorem homogeneous_N : P.N.IsHomogeneous (n-3) := by
  simpa only [Fintype.card_fin] using homogeneous_Nh P.σ P.a P.apex

theorem homogeneous_D : P.D.IsHomogeneous n := by
  simpa only [Fintype.card_fin] using homogeneous_Dh P.a

theorem N_ne : P.N ≠ 0 := by
  intro h
  exact numerator_ne P P.apex (by rw [h,map_zero])

theorem D_avoids_Z : ¬ X 2 ∣ P.D := by
  intro h
  have hp : Prime (X 2 : R) := prime_X
  obtain ⟨i,_,hi⟩ := (hp.dvd_finsetProd_iff P.L).mp h
  have he : L (0 : ℚ × ℚ) = X 2 := by simp [L]
  rw [← he] at hi
  have ha := (line_ker _ _).mpr hi
  rw [CData.L,line_L,sub_eq_zero] at ha
  exact P.nz i (dot_inj ha.symm)

/-- At any supporting line the restriction of N has at most one
parallel factor, including when the product is empty. -/
theorem N_order (e : ℕ) (he : X 2 ^ e ∣ P.N) : e ≤ 1 := by
  let i := P.apex
  have d := map_dvd (restrictAt P i) he
  rw [map_pow, show restrictAt P i (X 2) = _ from line_Z _, numerator] at d
  have hc : IsUnit (C (lineCoeff P.σ P.a i) : R) :=
    (isUnit_iff_ne_zero.mpr (P.coeff _)).map C
  have av (j : Fin n) (hij : i ≠ j) (hd : ¬ P.Parallel i j) :
      ¬ factor P i j ∣ dotForm (P.a i) ^ e := by
    intro h
    have hj := (factor_prime P hij).dvd_of_dvd_pow h
    obtain ⟨x,hz,hi,hj',_⟩ := Nodes.finite_exists P i j hij hd 1 (one_dvd _) (one_dvd _)
    rw [← line_Z] at hj
    obtain ⟨q,hq⟩ := hj
    have hval := congrArg (eval x) hq
    change eval x (restrictAt P i (X 2)) = eval x (factor P i j * q) at hval
    rw [factor, map_mul, eval_restrict P i hi, eval_restrict P i hi, hj', zero_mul,
      eval_X, hz] at hval
    exact one_ne_zero hval
  have dd := transfer P i (far_subset P i) (Q := 1) av (by
    rw [mul_one]
    exact hc.dvd_mul_left.mp d)
  rw [mul_one] at dd
  have hn := dot_ne (P.nz i)
  have hl := totalDegree_le_of_dvd_of_isDomain dd hn
  rw [((dot_hom _).pow e).totalDegree (pow_ne_zero _ hn), one_mul,
    (dot_hom _).totalDegree hn] at hl
  exact hl

theorem split_N : ∃ (e : ℕ) (A : R), P.N = X 2 ^ e * A ∧ ¬ X 2 ∣ A ∧ e ≤ 1 := by
  by_cases h : X 2 ∣ P.N
  · obtain ⟨A,ha⟩ := h
    refine ⟨1,A,by rw [pow_one,ha],?_,le_rfl⟩
    rintro ⟨Q,hq⟩
    have := N_order P 2 ⟨Q, by rw [ha,hq,sq,mul_assoc]⟩
    omega
  exact ⟨0,P.N,by rw [pow_zero,one_mul],h,Nat.zero_le _⟩

def stripped (A : R) (j : Fin 3) : R := P.D * pderiv j A - A * pderiv j P.D

theorem strip_F {e : ℕ} {A : R} (he : P.N = X 2 ^ e * A) {j : Fin 3} (hj : (2 : Fin 3) ≠ j) :
    P.F j = X 2 ^ e * stripped P A j := by
  change P.D * pderiv j P.N - P.N * pderiv j P.D = _
  rw [he,pderiv_mul,pderiv_pow,pderiv_X_of_ne hj]
  simp only [stripped]
  ring

/-- Keeping the third summand makes Euler's congruence an exact identity. -/
theorem euler {e : ℕ} {A : R} (he : P.N = X 2 ^ e * A) :
    X 0 * stripped P A 0 + X 1 * stripped P A 1 + X 2 * stripped P A 2 =
      -C ((3 : ℚ) + e) * A * P.D := by
  have hle : e ≤ n - 3 := by
    have h := totalDegree_le_of_dvd_of_isDomain (show X 2 ^ e ∣ P.N from ⟨A,he⟩) (N_ne P)
    rwa [totalDegree_X_pow,(homogeneous_N P).totalDegree (N_ne P)] at h
  have hh := homogeneous_N P
  rw [he] at hh
  have ha := Rank.cofactor_homogeneous (isHomogeneous_X_pow _ _)
    (pow_ne_zero _ (X_ne_zero _)) hh hle
  have h₁ := ha.sum_X_mul_pderiv
  have h₂ := (homogeneous_D P).sum_X_mul_pderiv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one, nsmul_eq_mul] at h₁ h₂
  have hcast : (n : R) = (↑(n - 3 - e) : R) + 3 + e := by
    have H : n = n - 3 - e + 3 + e := by have := P.hn; omega
    exact_mod_cast H
  simp only [stripped, map_add, map_natCast, map_ofNat]
  change X 0 * pderiv 0 A + (X 1 * pderiv 1 A + X 2 * pderiv 2 A) = _ at h₁
  change X 0 * pderiv 0 P.D + (X 1 * pderiv 1 P.D + X 2 * pderiv 2 P.D) = _ at h₂
  rw [hcast] at h₂
  linear_combination P.D * h₁ - A * h₂

theorem strip_avoids {e : ℕ} {A : R} (he : P.N = X 2 ^ e * A) (ha : ¬ X 2 ∣ A) :
    ¬ (X 2 ∣ stripped P A 0 ∧ X 2 ∣ stripped P A 1) := by
  rintro ⟨hx,hy⟩
  have hd := dvd_add (dvd_add (dvd_mul_of_dvd_right hx (X 0)) (dvd_mul_of_dvd_right hy (X 1)))
    (dvd_mul_right (X 2) (stripped P A 2))
  rw [euler P he, mul_assoc] at hd
  have hc : IsUnit (C ((3 : ℚ) + e) : R) := (isUnit_iff_ne_zero.mpr (by positivity)).map C
  have hp : Prime (X 2 : R) := prime_X
  exact D_avoids_Z P ((hp.dvd_or_dvd (hc.neg.dvd_mul_left.mp hd)).resolve_left ha)

end RoundTwo.Common

import RoundTwo.CyclicDegree
import RoundTwo.Rank
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic


noncomputable section
namespace RoundTwo.Common
open MvPolynomial Cyclic Finset
local notation "R" => MvPolynomial (Fin 3) ℚ

/-- A positive-degree linear polynomial over the coefficient field is prime. -/
theorem prime_linear {p : R} (hp : p.IsHomogeneous 1) (hn : p ≠ 0) : Prime p := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one (hp.totalDegree hn)
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  apply hn
  ext1 i
  simpa using hx i

theorem L_ne_zero (v : ℚ × ℚ) : L v ≠ 0 := by
  intro h
  have := congrArg (eval ![(0 : ℚ), 0, 1]) h
  simp [L] at this

theorem prime_L (v : ℚ × ℚ) : Prime (L v) :=
  prime_linear (homogeneous_L v) (L_ne_zero v)

def dotForm (v : ℚ × ℚ) : R := C v.1 * X 0 + C v.2 * X 1

def line (v : ℚ × ℚ) : R →+* R := eval₂Hom C ![X 0, X 1, dotForm v]

@[simp] theorem line_C (v : ℚ × ℚ) (r : ℚ) : line v (C r) = C r := by simp [line]
@[simp] theorem line_X (v : ℚ × ℚ) : line v (X 0) = X 0 := by simp [line]
@[simp] theorem line_Y (v : ℚ × ℚ) : line v (X 1) = X 1 := by simp [line]
@[simp] theorem line_Z (v : ℚ × ℚ) : line v (X 2) = dotForm v := by simp [line]

theorem line_L (u v : ℚ × ℚ) : line u (L v) = dotForm u - dotForm v := by
  simp [dotForm, L, line]

@[simp] theorem line_self (v : ℚ × ℚ) : line v (L v) = 0 := by simp [line_L]

theorem dot_inj : Function.Injective dotForm := by
  intro u v h
  have hx := congrArg (eval ![(1 : ℚ),0,0]) h
  have hy := congrArg (eval ![(0 : ℚ),1,0]) h
  exact Prod.ext (by simpa [dotForm] using hx) (by simpa [dotForm] using hy)

theorem dot_ne {v : ℚ × ℚ} (hv : v ≠ 0) : dotForm v ≠ 0 := by
  intro h
  apply hv
  apply dot_inj
  simpa [dotForm] using h

theorem dot_hom (v : ℚ × ℚ) : (dotForm v).IsHomogeneous 1 :=
  ((isHomogeneous_X _ _).C_mul _).add ((isHomogeneous_X _ _).C_mul _)

theorem line_hom (v : ℚ × ℚ) {p : R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (line v p).IsHomogeneous d := by
  have hx : ∀ i : Fin 3, (![X 0, X 1, dotForm v] i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact dot_hom v
  simpa only [one_mul] using! hp.eval₂ C ![X 0, X 1, dotForm v] (fun r => isHomogeneous_C _ r) hx

theorem line_sub_dvd (v : ℚ × ℚ) (p : R) : L v ∣ p - line v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hi : L v ∣ X i - line v (X i) := by
      fin_cases i
      · simp
      · simp
      · change L v ∣ X 2 - line v (X 2)
        rw [line_Z]
        exact dvd_refl _
    rw [map_mul, show p * X i - line v p * line v (X i) =
        p * (X i - line v (X i)) + (p - line v p) * line v (X i) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_left hp _)

theorem line_ker (v : ℚ × ℚ) (p : R) : line v p = 0 ↔ L v ∣ p := by
  constructor
  · intro h
    simpa only [h, sub_zero] using line_sub_dvd v p
  · rintro ⟨q,rfl⟩
    simp

theorem line_eval (v : ℚ × ℚ) (x : Fin 3 → ℚ) (hx : eval x (L v) = 0) (p : R) :
    eval x (line v p) = eval x p := by
  obtain ⟨q,hq⟩ := line_sub_dvd v p
  have h := congrArg (eval x) hq
  rw [map_sub, map_mul, hx, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem line_degree (v : ℚ × ℚ) (p : R) : (line v p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  exact (line_hom v (homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.le_of_lt_succ (mem_range.mp hi))

theorem line_degree_dvd (v : ℚ × ℚ) {p q : R} {d : ℕ} (hp : p.IsHomogeneous d)
    (hn : line v p ≠ 0) (hq : q ∣ p) : (line v q).totalDegree = q.totalDegree := by
  obtain ⟨r,rfl⟩ := hq
  have np : q * r ≠ 0 := fun h => hn (by rw [h,map_zero])
  have h := ((line_hom v hp).totalDegree hn).trans (hp.totalDegree np).symm
  rw [map_mul] at hn h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul np) (right_ne_zero_of_mul np)] at h
  have := line_degree v r
  have := line_degree v q
  omega

theorem linear_multiple {u v : ℚ × ℚ} (hu : u ≠ 0) (hd : det u v = 0) :
    dotForm u - dotForm v ∣ dotForm u ∨ u = v := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, v = (t*u.1,t*u.2) := by
    unfold det at hd
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
      refine ⟨v.2/u.2, Prod.ext ?_ (div_mul_cancel₀ _ h').symm⟩
      change v.1 = _ * u.1
      rw [h,mul_zero]
      simpa [h,h'] using hd
    · refine ⟨v.1/u.1, Prod.ext (div_mul_cancel₀ _ h).symm ?_⟩
      change v.2 = _ * u.2
      field_simp
      simpa only [mul_comm] using sub_eq_zero.mp hd
  subst v
  by_cases h : t = 1
  · right
    simp [h]
  left
  have he : dotForm u - dotForm (t*u.1,t*u.2) = C (1-t) * dotForm u := by
    simp only [dotForm, map_sub, map_mul, map_one]
    ring
  rw [he]
  have h' : IsUnit (C (1-t) : R) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))).map C
  exact (h'.mul_left_dvd).mpr (dvd_refl _)

end RoundTwo.Common

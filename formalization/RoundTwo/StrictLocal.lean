import RoundTwo.CommonRestriction
import RoundTwo.LossLocal

/-! # A fifth condition at a parallel pair

An isolated square cannot be written as a denominator multiple plus critical
multiples. The argument uses restriction and cancellation in a polynomial
domain, before evaluating at a single crossing.
-/

noncomputable section
namespace RoundTwo.Strict
open MvPolynomial Common Jets Finset
variable {n : ℕ} (P : CData n) {i j : Fin n}

theorem nonadj (hp : P.Parallel i j) : ¬ P.Adj i j := by
  unfold CData.Parallel at hp
  rintro (rfl|rfl)
  · exact (P.adj i).ne' hp
  · apply (P.adj j).ne'
    change Cyclic.det (P.a j) (P.a (P.σ j)) = 0
    unfold Cyclic.det at *
    linear_combination -hp

def dot (i : Fin n) (Y Z : Form ℚ) := C (P.a i).1 * Y + C (P.a i).2 * Z

theorem parallel_dot (hp : P.Parallel i j) (x : Fin 3 → ℚ) (Y Z : Form ℚ)
    (hz : eval x (dot P i Y Z) = 0) : eval x (dot P j Y Z) = 0 := by
  simp only [dot, map_add, map_mul, eval_C] at hz ⊢
  unfold CData.Parallel Cyclic.det at hp
  by_cases h : (P.a i).1 = 0
  · have hn : (P.a i).2 ≠ 0 := fun e => P.nz i (Prod.ext h e)
    apply mul_left_cancel₀ hn
    linear_combination (P.a j).2 * hz - (eval x Y) * hp
  · apply mul_left_cancel₀ h
    linear_combination (P.a j).1 * hz + (eval x Z) * hp

theorem restrict_combination (i : Fin n) (R Y Z : Form ℚ) :
    restrictAt P i (P.D * R + (P.F 0 * Y + P.F 1 * Z)) =
    restrictAt P i P.N * (∏ l ∈ others i, factor P i l) * restrictAt P i (dot P i Y Z) := by
  have hd : restrictAt P i P.D = 0 := by
    rw [CData.D,Cyclic.Dh,map_prod]
    exact prod_eq_zero (mem_univ i) (line_self _)
  have hx : restrictAt P i (pderiv 0 (P.L i)) = -C (P.a i).1 := by
    simp [restrictAt,CData.L,Cyclic.L,pderiv_X]
  have hy : restrictAt P i (pderiv 1 (P.L i)) = -C (P.a i).2 := by
    simp [restrictAt,CData.L,Cyclic.L,pderiv_X]
  rw [map_add,map_mul,hd,map_add,map_mul,map_mul,F_line,F_line,hx,hy,dot,
    map_add,map_mul,map_mul]
  simp only [restrictAt,line_C]
  ring

theorem isolated_square (h : i ≠ j) (hp : P.Parallel i j)
    (c : Chart (P.L i) (P.L j)) {Q : Form ℚ} (hq : eval c.point Q ≠ 0)
    (R Y Z : Form ℚ) :
    P.L i ^ 2 * Q ≠ P.D * R + (P.F 0 * Y + P.F 1 * Z) := by
  intro he
  have hi := congrArg (restrictAt P i) he
  rw [restrict_combination,map_mul,map_pow,show restrictAt P i (P.L i) = 0 from line_self _,
    zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hi
  have hd := (mul_eq_zero.mp hi.symm).resolve_left
    (mul_ne_zero (numerator_ne P i) (product_ne P i (Subset.refl _)))
  have hz : eval c.point (dot P i Y Z) = 0 := by
    rw [← line_eval (P.a i) _ c.point_left,show line (P.a i) (dot P i Y Z) = 0 from hd,map_zero]
  have hj := congrArg (restrictAt P j) he
  rw [restrict_combination,map_mul,map_pow] at hj
  obtain ⟨A,B,hN⟩ := Loss.numerator P h (nonadj P hp)
  have hN' : restrictAt P j P.N = factor P j i * restrictAt P j A := by
    rw [hN,map_add,map_mul,map_mul,show restrictAt P j (P.L j) = 0 from line_self _,
      zero_mul, add_zero]
  have hm : i ∈ others j := mem_erase.mpr ⟨h,mem_univ i⟩
  rw [hN',← mul_prod_erase (others j) (factor P j) hm] at hj
  have hc : restrictAt P j Q = restrictAt P j A *
      (∏ l ∈ (others j).erase i, factor P j l) * restrictAt P j (dot P j Y Z) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (factor_ne P h.symm))
    rw [show factor P j i ^ 2 * restrictAt P j Q = _ from hj]
    ring
  have hk := congrArg (eval c.point) hc
  rw [map_mul,restrictAt, line_eval _ _ c.point_right, line_eval _ _ c.point_right,
    parallel_dot P hp _ _ _ hz,mul_zero] at hk
  exact hq hk

end RoundTwo.Strict

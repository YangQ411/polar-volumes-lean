import RoundTwo.BoundGeometry
import RoundTwo.Residual

noncomputable section
namespace RoundTwo.Bound
open MvPolynomial
variable {n B k e : ℕ} {P : CData n} {x : ℝ × ℝ} {v : ℝ}
  {G H : MvPolynomial (Fin 3) ℚ}

theorem reduced_point (st : Stationary P x v) (r : Reduced P e G H) :
    point x G = 0 ∧ point x H = 0 := by
  constructor
  · have a := st.xpos
    rwa [r.left,map_mul,map_pow,point_Z,one_pow,one_mul] at a
  · have a := st.ypos
    rwa [r.right,map_mul,map_pow,point_Z,one_pow,one_mul] at a

theorem value_term (st : Stationary P x v) (j : Fin (B+1)) :
    point x (Residual.cleared (X 2) P.D P.N n k j) =
      point x P.D ^ (B+2) * v^j.val := by
  simp only [Residual.cleared,map_mul,map_pow,point_Z,one_pow,one_mul,st.scalar,mul_pow]
  rw [← mul_assoc, ← pow_add, show B+2-j.val+j.val = B+2 by omega]

theorem scalar_relation (st : Stationary P x v) (r : Reduced P e G H)
    (c : Fin (B+1) → ℚ) {U W : MvPolynomial (Fin 3) ℚ}
    (rel : (∑ j, c j • Residual.cleared (X 2) P.D P.N n k j) = G * U + H * W) :
    (∑ j, (c j : ℝ) * v^j.val) = 0 := by
  obtain ⟨hg,hh⟩ := reduced_point st r
  have he := congrArg (point x) rel
  rw [map_sum,map_add,map_mul,map_mul,hg,hh,zero_mul,zero_mul,zero_add] at he
  apply (mul_eq_zero.mp (show point x P.D ^ (B+2) * (∑ j, (c j : ℝ) * v^j.val) = 0 from ?_)).resolve_left
    (pow_ne_zero _ st.den)
  rw [Finset.mul_sum, ← he]
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPolynomial.smul_eq_C_mul, map_mul, point_C, value_term st, mul_left_comm]

theorem budget_eq (hn : 3 ≤ n) : (budget n : ℤ) = 2*(n:ℤ)^2 - 11*n + 16 := by
  unfold budget
  have : 3 ≤ (n:ℤ) := by exact_mod_cast hn
  zify [hn]
  ring

theorem budget_table : [3,4,5,6,7,8,9,10,11].map budget = [1,4,11,22,37,56,79,106,137] := by
  decide

end RoundTwo.Bound

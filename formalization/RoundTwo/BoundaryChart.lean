import RoundTwo.BoundaryRows
import Mathlib.Tactic.FinCases

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Gen

variable {n : ℕ} {k : Type} [Field k] [CharZero k] [Algebra (K n) k]

def affine (x : Fin 2 → k) : Fin 3 → k := ![x 0,x 1,1]

omit [CharZero k] in
theorem affine_eval (x : Fin 2 → k) (p : MvPolynomial (Fin 3) k) :
    eval (affine x) p = eval x (Cyclic.Zchart p) := by
  induction p using MvPolynomial.induction_on with
  | C v => simp [Cyclic.Zchart]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,hp]
    fin_cases j <;> simp [affine,Cyclic.Zchart]

theorem eval_Fh (x : Fin 3 → k) (j : Fin 3) :
    aeval x (Fh (rows n) j) = eval x (Fh (liftRows n k) j) := by
  rw [aeval_def,eval₂_eq_eval_map,Fh,Cyclic.map_Fh]
  rfl

theorem eval_F (x : Fin 2 → k) (j : Fin 2) :
    aeval x (F (rows n) j) = eval (affine x) (Fh (liftRows n k) j.castSucc) := by
  rw [aeval_def,eval₂_eq_eval_map,F,Cyclic.map_F,affine_eval,Fh,Cyclic.Zchart_Fh]
  rfl

theorem eval_N (x : Fin 2 → k) :
    aeval x (N (rows n)) = eval (affine x) (Cyclic.Nh (σ n) (liftRows n k) 0) := by
  rw [aeval_def,eval₂_eq_eval_map,N,Cyclic.map_N,affine_eval]
  rfl

omit [CharZero k] in
theorem eval_D (x : Fin 2 → k) :
    aeval x (D (rows n)) = eval (affine x) (Cyclic.Dh (liftRows n k)) := by
  rw [aeval_def,eval₂_eq_eval_map,D,Cyclic.map_D,affine_eval,Cyclic.Zchart_Dh]
  rfl

omit [CharZero k] in
theorem eval_l (x : Fin 2 → k) (i : Index n) :
    aeval x (Cyclic.l (rows n i)) = eval (affine x) (Cyclic.L (liftRows n k i)) := by
  simp [Cyclic.l,Cyclic.L,affine,liftRows,Cyclic.specialize]

end RoundTwo.Boundary

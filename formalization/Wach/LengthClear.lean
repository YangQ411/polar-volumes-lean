import Wach.LengthChart
import Wach.R13_WEIGHTS

noncomputable section
namespace Wach.Frame
open TrivSqZeroExt
variable {K : Type*} [Field K] (P : Frame K 4)

theorem dAi_diff (x d : Pt K) (i : Fin 4) :
    2*P.dAi x d i = P.Ai (x+d) i - P.Ai (x-d) i := by
  have e : others i = {i+2,i+3} := by fin_cases i <;> decide
  have n : i+2 ≠ i+3 := by fin_cases i <;> decide
  rw [dAi, fourAi, fourAi, Ai, e, Finset.prod_pair n, P.dual_k, P.dual_slack, P.dual_slack]
  rw [DualNumber.snd_mul,snd_inl,fst_inl,zero_mul,add_zero]
  change 2 * (P.k i * (P.slack x (i+2) * dot (P.w (i+3)) d +
    dot (P.w (i+2)) d * P.slack x (i+3))) = _
  simp [slack,dot]
  ring

theorem dA_eq [CharZero K] (h : P.Proper) (x d : Pt K) (i : Fin 4) :
    P.dA x d = P.alpha i * dot (P.w i) d + P.beta i * dot (P.w (i+2)) d := by
  have e : 2*P.dA x d = P.A (x+d) - P.A (x-d) := by
    rw [P.dA_sum,total,Finset.mul_sum,A,A,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => P.dAi_diff x d j
  rw [P.decomposeA h.1 _ i, P.decomposeA h.1 _ i] at e
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  simp only [slack,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e ⊢
  linear_combination e

end Wach.Frame
import Wach.Cyclic
import Mathlib.Algebra.Algebra.Rat
import Wach.R13_PRECISION

noncomputable section
namespace Wach.Frame
open MvPolynomial
variable {n : ℕ} [NeZero n] (P : Frame ℝ n)

def row (z : Pt ℝ) (i : Fin n) : Pt ℝ :=
  (-(P.w i).1 / P.slack z i,-(P.w i).2 / P.slack z i)

def priorN (z : Pt ℝ) (o : Fin n) (x : Pt ℝ) : ℝ :=
  eval ![x.1,x.2] (RoundTwo.Cyclic.N (Equiv.addRight (1 : Fin n)) (P.row z) o)

def priorD (z x : Pt ℝ) : ℝ := eval ![x.1,x.2] (RoundTwo.Cyclic.D (P.row z))

omit [NeZero n] in
theorem prior_slack (z x : Pt ℝ) (hz : P.Inside z) (i : Fin n) :
    eval ![x.1,x.2] (RoundTwo.Cyclic.l (P.row z i)) = P.slack (z+x) i / P.slack z i := by
  have := hz i
  simp [RoundTwo.Cyclic.l,row]
  field_simp
  simp [slack,dot]
  ring

theorem prior_D (z x : Pt ℝ) (hz : P.Inside z) :
    P.priorD z x = P.D (z+x) / P.D z := by
  simp only [priorD,RoundTwo.Cyclic.D,map_prod,P.prior_slack z x hz,Finset.prod_div_distrib,D]

theorem prior_N (hn : 3 ≤ n) (z x : Pt ℝ) (hz : P.Inside z) (o : Fin n) :
    P.sense * (2 * P.priorN z o x) = P.A (z+x) / P.D z := by
  have e := congrArg (eval ![x.1,x.2]) (RoundTwo.Cyclic.cyclic_aff
    (Equiv.addRight (1 : Fin n)) (P.row z) o (step_ne hn))
  simp only [map_mul,map_sum,map_ofNat,map_prod,eval_C,P.prior_slack z x hz] at e
  rw [priorN,e,Finset.mul_sum,A,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (∏ j ∈ others i, P.slack z j) * P.slack z (i+1) * P.slack z i = P.D z := by
    rw [(P.twoOmissions hn z i).1]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hp : 0 < ∏ j ∈ others i, P.slack z j := Finset.prod_pos fun _ _ => hz _
  have h0 := hz i
  have h1 := hz (i+1)
  change P.sense * (RoundTwo.Cyclic.det (P.row z i) (P.row z (i+1)) *
    ∏ j ∈ others i, P.slack (z+x) j / P.slack z j) = _
  rw [Finset.prod_div_distrib,← hd,Ai,k]
  simp only [RoundTwo.Cyclic.det,row,det]
  field_simp
  <;> ring

end Wach.Frame

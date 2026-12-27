import Wach.Inverse
namespace Wach.Frame
open Table
variable {K : Type*} [Field K] (P : Frame K 4)
def coeff (i : Fin 4) := P.k (i+1) * P.slack (P.v i) (i+3)
def evalPair (p : Cells K) (i : Fin 4) :=
  P.coeff i * (p (i+1)*P.slack (P.v (i+1)) i + p (i+2)*P.slack (P.v (i+2)) i)
def avoid (p : Cells K) := ∀ i, P.evalPair p i + P.evalPair p (i+2) ≠ 0

theorem slopeDiff (h : P.Incident) (i : Fin 4) :
    P.k (i+1)*(P.slack (P.v (i+2)) i-P.slack (P.v (i+1)) i) =
    P.sense*det (P.w i) (P.w (i+2))*P.slack (P.v (i+2)) (i+1) := by
  obtain ⟨a,b⟩ := P.cramer h (P.v (i+2)) (i+1)
  rw [show i+1+1=i+2 by fin_cases i <;> decide,(h (i+2)).1] at a b
  conv_lhs => rhs; unfold slack dot
  unfold det
  linear_combination -(P.w i).1*a - (P.w i).2*b

theorem oppositeSlope (h : P.Incident) (i : Fin 4) :
    P.coeff i*(P.slack (P.v (i+2)) i-P.slack (P.v (i+1)) i) +
    P.coeff (i+2)*(P.slack (P.v i) (i+2)-P.slack (P.v (i+3)) (i+2))=0 := by
  have a := P.slopeDiff h i
  have b := P.slopeDiff h (i+2)
  unfold coeff
  rw [show i+2+3=i+1 by fin_cases i <;> decide]
  rw [show i+2+2=i by fin_cases i <;> decide,show i+2+1=i+3 by fin_cases i <;> decide] at b
  rw [show i+2+1=i+3 by fin_cases i <;> decide]
  unfold det at a b
  linear_combination P.slack (P.v i) (i+3)*a + P.slack (P.v (i+2)) (i+1)*b

theorem marginsStep {p u : Cells K} (hp : total p=1) (h : matchMargins u p) (i : Fin 4) :
    u (i+1) = total u*p (i+1)-(u i-total u*p i) := by
  obtain ⟨a,b⟩ := h
  unfold row at a
  unfold col at b
  have c := Table.sum4 u
  rw [Table.sum4] at hp
  fin_cases i <;> norm_num
  · linear_combination a
  · linear_combination -c-b-total u*hp
  · linear_combination -c-a-total u*hp
  · linear_combination b

theorem keep (h : P.Incident) {u p : Cells K} (hu : P.avoid u)
    (hp : total p=1) (hm : matchMargins u p) (i : Fin 4) :
    P.evalPair p i + P.evalPair p (i+2) ≠ 0 := by
  intro hz
  apply hu i
  have a := marginsStep hp hm i
  have b := marginsStep hp hm (i+1)
  have c := marginsStep hp hm (i+2)
  have e := P.oppositeSlope h i
  unfold evalPair at hz ⊢
  rw [show i+2+1=i+3 by fin_cases i <;> decide] at c hz ⊢
  rw [show i+2+2=i by fin_cases i <;> decide] at hz ⊢
  rw [show i+1+1=i+2 by fin_cases i <;> decide] at b
  rw [c,b,a]
  linear_combination total u*hz + (u i-total u*p i)*e

theorem validRecovery (h : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    {u p : Cells K} (hu : P.avoid u) (hp : openPoint P.ratio p)
    (hc : crit P.ratio u p) :
    P.Valid (P.bary p) ∧ P.prob (P.bary p)=p := by
  apply P.inverseOn h hk hp
  intro i he
  have hr := P.residual h hk hp i
  rw [he,mul_zero,zero_mul] at hr
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right (hp.2.2 _))).resolve_left (hk i)
  apply P.keep h hu hp.2.1 ((critical_iff hp u).mp hc) i
  unfold evalPair
  rw [← P.slack4 h hp.2.1,← P.slack4 h hp.2.1,hh,he]
  ring

end Wach.Frame

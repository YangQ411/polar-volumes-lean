import Wach.Lines
noncomputable section
namespace Wach.Frame
variable {K : Type*} [Field K] (P : Frame K 4)

def alpha (i : Fin 4) := P.k (i+1) * P.slack (P.v (i+1)) (i+3)
def beta (i : Fin 4) := P.k i * P.slack (P.v i) (i+3)

theorem cramerSlack (h : P.Incident) (x : Pt K) (i j : Fin 4) :
    P.k i * P.slack x j = P.k i * P.slack (P.v i) j +
      P.sense * (P.slack x (i+1)*det (P.w i) (P.w j) -
      P.slack x i*det (P.w (i+1)) (P.w j)) := by
  obtain ⟨a,b⟩ := P.cramer h x i
  unfold det
  unfold slack dot at a b ⊢
  linear_combination -(P.w j).1*a - (P.w j).2*b

theorem decomposeA (h : P.Incident) (x : Pt K) (i : Fin 4) :
    P.A x = P.alpha i * P.slack x i + P.beta i * P.slack x (i+2) := by
  have e := P.cramerSlack h x i (i+3)
  have f := P.cramerSlack h x (i+1) (i+3)
  rw [show i+1+1=i+2 by fin_cases i <;> decide] at f
  have g : P.k (i+2) = P.sense*det (P.w (i+2)) (P.w (i+3)) := by
    unfold k
    rw [show i+2+1=i+3 by fin_cases i <;> decide]
  have d : P.k (i+3) = -P.sense*det (P.w i) (P.w (i+3)) := by
    unfold k det
    rw [show i+3+1=i by fin_cases i <;> decide]
    ring
  have s : P.A x = P.Ai x i+P.Ai x (i+1)+P.Ai x (i+2)+P.Ai x (i+3) := by
    unfold A
    rw [Fin.sum_univ_four]
    fin_cases i <;> norm_num <;> ring
  rw [s]
  simp only [fourAi,g,d,alpha,beta,
    show i+1+2=i+3 by fin_cases i <;> decide,show i+1+3=i by fin_cases i <;> decide,
    show i+2+2=i by fin_cases i <;> decide,show i+2+3=i+1 by fin_cases i <;> decide,
    show i+3+2=i+1 by fin_cases i <;> decide,show i+3+3=i+2 by fin_cases i <;> decide]
  linear_combination P.slack x (i+2)*e+P.slack x i*f

theorem coefficients_ne (h : P.Proper) (i : Fin 4) : P.alpha i ≠ 0 ∧ P.beta i ≠ 0 := by
  have a := h.2.2.2.1 (i+3)
  have b := h.2.2.2.2 (i+3)
  unfold H at a
  unfold J at b
  rw [show i+3+1=i by fin_cases i <;> decide] at a
  rw [show i+3+2=i+1 by fin_cases i <;> decide] at b
  exact ⟨mul_ne_zero (h.2.2.1 _) b,mul_ne_zero (h.2.2.1 _) a⟩
end Wach.Frame

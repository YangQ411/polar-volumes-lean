import Wach.Surface
noncomputable section
namespace Wach.Frame
open Table
variable {K : Type*} [Field K] (P : Frame K 4)

theorem edgeStep (h : P.Incident) (i : Fin 4) :
    P.k i * P.slack (P.v i) (i+2) =
    P.k (i+1) * P.slack (P.v (i+1)) i := by
  have e : i+1+1=i+2 := by fin_cases i <;> decide
  obtain ⟨a,b⟩ := P.cramer h (P.v (i+1)) i
  rw [(h (i+1)).1] at a b
  have g := (h (i+1)).2
  rw [e] at g
  rw [show P.slack (P.v i) (i+2) = (P.slack (P.v i) (i+2) -
    P.slack (P.v (i+1)) (i+2)) by rw [g,sub_zero]]
  conv_lhs => rhs; unfold slack dot
  conv_rhs => lhs; unfold k det; rw [e]
  linear_combination (P.w (i+2)).1*a + (P.w (i+2)).2*b

theorem slack4 {p : Cells K} (h : P.Incident) (hp : total p=1) (i : Fin 4) :
    P.slack (P.bary p) i =
     p (i+1)*P.slack (P.v (i+1)) i+p (i+2)*P.slack (P.v (i+2)) i := by
  have f : P.slack (P.bary p) i = ∑ j, p j * P.slack (P.v j) i := by
    unfold slack bary dot
    simp only [Finset.mul_sum, mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    unfold total at hp
    rw [hp]
    simp only [Fin.sum_univ_four]
    ring
  rw [f,Fin.sum_univ_four]
  have h3 := (h (i+3)).2
  rw [show i+3+1=i by fin_cases i <;> decide] at h3
  have h0 := (h i).1
  fin_cases i <;> norm_num at h3 h0 ⊢ <;> simp [h0,h3] <;> ring

theorem cycleQuad (hk : ∀ i, P.k i ≠ 0) {p : Cells K} (hp : quad P.ratio p) (i : Fin 4) :
    P.k (i+1)*P.k (i+3)*(p i*p (i+2)) =
    P.k i*P.k (i+2)*(p (i+1)*p (i+3)) := by
  have h1 := hk 1
  have h3 := hk 3
  unfold quad ratio at hp
  field_simp at hp
  fin_cases i <;> norm_num <;> first | linear_combination hp | linear_combination -hp

theorem residual (h : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    {p : Cells K} (hp : openPoint P.ratio p) (i : Fin 4) :
    P.k i * P.slack (P.bary p) (i+2) * p (i+1) =
    P.k (i+1) * P.slack (P.bary p) i * p i := by
  have q := P.cycleQuad hk hp.1 i
  have e := P.edgeStep h i
  have e' := P.edgeStep h (i+2)
  have s : i+2+1=i+3 := by fin_cases i <;> decide
  have t : i+2+2=i := by fin_cases i <;> decide
  rw [s,t] at e'
  rw [P.slack4 h hp.2.1,P.slack4 h hp.2.1,s,t]
  apply mul_left_cancel₀ (hk (i+3))
  linear_combination
    P.k (i+3)*p i*p (i+1)*e - P.k i*p (i+1)*p (i+3)*e' -
      P.slack (P.v (i+2)) i*q

theorem inverseIdentity (h : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    {p : Cells K} (hp : openPoint P.ratio p) :
    ∀ i, P.Ai (P.bary p) i = P.A (P.bary p) * p i := by
  let x := P.bary p
  have eq : ∀ i : Fin 4, P.Ai x i * p (i+1) = P.Ai x (i+1) * p i := by
    intro i
    rw [fourAi,fourAi,show i+1+2=i+3 by fin_cases i <;> decide,
      show i+1+3=i by fin_cases i <;> decide]
    change P.k i * (P.slack x (i+2)*P.slack x (i+3))*p (i+1) =
        P.k (i+1)*(P.slack x (i+3)*P.slack x i)*p i
    have he := P.residual h hk hp i
    change P.k i * P.slack x (i+2) * p (i+1) =
      P.k (i+1) * P.slack x i * p i at he
    linear_combination P.slack x (i+3)*he
  let f := fun i => P.Ai x i / p i
  have step (i : Fin 4) : f i = f (i+1) := (div_eq_div_iff (hp.2.2 i) (hp.2.2 _)).mpr (eq i)
  have const (i : Fin 4) : f i = f 0 := by
    fin_cases i
    · rfl
    · exact (step 0).symm
    · exact ((step 0).trans (step 1)).symm
    · exact step 3
  have he (i : Fin 4) : P.Ai x i = f 0*p i := (div_eq_iff (hp.2.2 i)).mp (const i)
  have ha : P.A x = f 0 := by
    unfold A
    simp_rw [he,← Finset.mul_sum]
    exact (show f 0 * total p = f 0 by rw [hp.2.1,mul_one])
  intro i
  exact (he i).trans (congrArg (· * p i) ha.symm)

theorem inverseOn (h : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    {p : Cells K} (hp : openPoint P.ratio p)
    (hs : ∀ i, P.slack (P.bary p) i ≠ 0) :
    P.Valid (P.bary p) ∧ P.prob (P.bary p) = p := by
  have he := P.inverseIdentity h hk hp
  have ha : P.A (P.bary p) ≠ 0 := by
    intro hz
    have hn := he 0
    rw [fourAi,hz,zero_mul] at hn
    exact mul_ne_zero (hk 0) (mul_ne_zero (hs _) (hs _)) hn
  refine ⟨⟨hs,ha⟩,?_⟩
  funext i
  exact (div_eq_iff ha).mpr ((he i).trans (mul_comm _ _))

theorem image (h : P.Incident) (hk : ∀ i, P.k i ≠ 0) (p : Cells K) :
    (∃ x, P.Valid x ∧ P.prob x = p) ↔
    openPoint P.ratio p ∧ ∀ i, P.slack (P.bary p) i ≠ 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨P.containment hk hx,by rw [P.precision (by decide) h x hx.2]; exact hx.1⟩
  · rintro ⟨hp,hs⟩
    exact ⟨_,P.inverseOn h hk hp hs⟩
end Wach.Frame

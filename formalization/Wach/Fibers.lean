import Wach.Lines
noncomputable section
namespace Wach.Frame
open Table
variable {K : Type*} [Field K] (P : Frame K 4)
theorem sumRot (p : Cells K) (i : Fin 4) :
    total p = p i+p (i+1)+p (i+2)+p (i+3) := by
  rw [sum4]
  fin_cases i <;> norm_num <;> ring

theorem eqRot {p q : Cells K} (i : Fin 4) (a : p i=q i)
    (b : p (i+1)=q (i+1)) (c : p (i+2)=q (i+2)) (d : p (i+3)=q (i+3)) : p=q := by
  funext j
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact d

theorem lineEquations (h : P.Proper) (i : Fin 4)
    (hd : det (P.w i) (P.w (i+2)) ≠ 0) (p : Cells K) (t : K) :
    p=P.pairLine i t ↔
      total p=1 ∧ p (i+1)+p (i+2)=t ∧
      p (i+1)*P.H i+p (i+2)*P.J i=0 ∧
      p (i+3)*P.H (i+2)+p i*P.J (i+2)=0 := by
  obtain ⟨a,b,c,d⟩ := P.lineCells i t
  have h1 := (P.finitePair h i).mpr hd
  have h2 := (P.finitePair h (i+2)).mpr (by
    rw [show i+2+2=i by fin_cases i <;> decide]
    intro he
    apply hd
    unfold det at he ⊢
    linear_combination -he)
  rw [sumRot p i]
  constructor
  · rintro rfl
    rw [a,b,c,d]
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
  · rintro ⟨s,r,f,g⟩
    apply eqRot i
    · rw [a,eq_div_iff h2]
      linear_combination g - P.H (i+2)*(s-r)
    · rw [b,eq_div_iff h1]
      linear_combination P.J i*r-f
    · rw [c,eq_div_iff h1]
      linear_combination f-P.H i*r
    · rw [d,eq_div_iff h2]
      linear_combination P.J (i+2)*(s-r)-g

theorem deleted_iff (h : P.Proper) (i : Fin 4) (p : Cells K) :
    P.deleted i p ↔ det (P.w i) (P.w (i+2)) ≠ 0 ∧
      ∃ t, t ≠ 0 ∧ 1-t ≠ 0 ∧ p=P.pairLine i t := by
  constructor
  · intro hp
    have a := P.parallelEmpty h hp
    have b := P.pairSum h (P.oppDeleted h hp)
    rw [show i+2+1=i+3 by fin_cases i <;> decide,show i+2+2=i by fin_cases i <;> decide] at b
    let t := p (i+1)+p (i+2)
    have e := (P.lineEquations h i a p t).mpr ⟨hp.1.2.1,rfl,P.pairSum h hp,b⟩
    refine ⟨a,t,?_,?_,e⟩
    · intro hz
      apply hp.1.2.2 (i+1)
      rw [e,(P.lineCells i t).2.1,hz,zero_mul,zero_div]
    · intro hz
      apply hp.1.2.2 (i+3)
      rw [e,(P.lineCells i t).2.2.2,hz,zero_mul,zero_div]
  · rintro ⟨hd,t,ht,ht',e⟩
    obtain ⟨s,_,f,g⟩ := (P.lineEquations h i hd p t).mp e
    refine ⟨⟨P.cycBackward h i p f g,s,?_⟩,by rw [P.slack4 h.1 s]; exact f⟩
    have h1 := (P.finitePair h i).mpr hd
    have h2 := (P.finitePair h (i+2)).mpr (by
      rw [show i+2+2=i by fin_cases i <;> decide]
      intro he
      apply hd
      unfold det at he ⊢
      linear_combination -he)
    obtain ⟨a,b,c,d⟩ := P.lineCells i t
    rw [e]
    intro j
    have hj : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl|rfl|rfl|rfl
    · rw [a]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht') (h.2.2.2.1 _)) h2
    · rw [b]; exact div_ne_zero (mul_ne_zero ht (h.2.2.2.2 _)) h1
    · rw [c]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) (h.2.2.2.1 _)) h1
    · rw [d]; exact div_ne_zero (mul_ne_zero ht' (h.2.2.2.2 _)) h2
end Wach.Frame

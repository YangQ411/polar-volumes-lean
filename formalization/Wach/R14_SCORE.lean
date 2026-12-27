import Mathlib.Tactic.FinCases
import Wach.Core
import Wach.Margins
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace Wach
namespace Table
variable {K : Type*} [Field K]

abbrev Cells (K : Type*) := Fin 4 → K

def row (p : Cells K) := p 0+p 1
def col (p : Cells K) := p 0+p 3
def quad (d : K) (p : Cells K) := p 0*p 2=d*p 1*p 3
def openPoint (d : K) (p : Cells K) := quad d p ∧ total p=1 ∧ ∀ i, p i ≠ 0
def tangent (d : K) (p v : Cells K) :=
  v 0*p 2+p 0*v 2=d*(v 1*p 3+p 1*v 3)
def crit (d : K) (u p : Cells K) :=
  ∀ v, tangent d p v → homogeneousScore u p v=0
def matchMargins (u p : Cells K) :=
  row u=total u*row p ∧ col u=total u*col p
def fill (r s t : K) : Cells K := ![t,r-t,1-r-s+t,s-t]

theorem sum4 (p : Cells K) : total p=p 0+p 1+p 2+p 3 := by
  simp [total,Fin.sum_univ_succ]; ring

theorem logTangent {p : Cells K} {d : K} (h : openPoint d p) (v : Cells K) :
    tangent d p v ↔ v 0/p 0+v 2/p 2=v 1/p 1+v 3/p 3 := by
  have h0 := h.2.2 0
  have h1 := h.2.2 1
  have h2 := h.2.2 2
  have h3 := h.2.2 3
  rw [← mul_right_inj' (mul_ne_zero h0 h2)]
  conv_rhs => rhs; rw [show p 0*p 2=d*p 1*p 3 from h.1]
  unfold tangent
  field_simp


theorem critical_iff {p : Cells K} {d : K} (h : openPoint d p) (u : Cells K) :
    crit d u p ↔ matchMargins u p := by
  have h0 := h.2.2 0
  have h1 := h.2.2 1
  have h2 := h.2.2 2
  have h3 := h.2.2 3
  constructor
  · intro e
    have er := e ![p 0,p 1,0,0] (by simp [tangent,show p 0*p 2=d*p 1*p 3 from h.1,← mul_assoc])
    have ec := e ![p 0,0,0,p 3] (by simp [tangent,show p 0*p 2=d*p 1*p 3 from h.1,← mul_assoc])
    simp [homogeneousScore, h.2.1,score,Fin.sum_univ_succ, sum4, h0,h1,h3] at er ec
    unfold matchMargins row col
    rw [sum4]
    constructor
    · linear_combination er
    · linear_combination ec
  · rintro ⟨er,ec⟩ v tv
    have logv := (logTangent h v).mp tv
    have hs := h.2.1
    unfold row at er
    unfold col at ec
    unfold homogeneousScore
    rw [h.2.1,div_one,sum4 v]
    have hv : v 0+v 1+v 2+v 3 =
        p 0*(v 0/p 0)+p 1*(v 1/p 1)+p 2*(v 2/p 2)+p 3*(v 3/p 3) := by
      field_simp
    rw [hv]
    have eh := sum4 u
    rw [sum4] at hs
    unfold score
    rw [Fin.sum_univ_four]
    linear_combination
      (u 0-total u*p 0)*logv +
      (v 1/p 1-v 2/p 2)*er + (v 3/p 3-v 2/p 2)*ec -
      (v 2/p 2)*eh - (total u*(v 2/p 2))*hs

def root (d r s t : K) : Prop :=
  Margins.eqn d r s t = 0 ∧ ∀ i, fill r s t i ≠ 0

theorem fill_iff {d r s t : K} : openPoint d (fill r s t) ↔ root d r s t := by
  have hs : total (fill r s t) = 1 := by rw [sum4]; simp [fill]; ring
  unfold openPoint
  rw [hs]
  simp [quad,root,fill,Margins.eqn,sub_eq_zero]

theorem fill_margins (r s t : K) :
    row (fill r s t)=r ∧ col (fill r s t)=s := by
  simp [row,col,fill]

theorem recover {p : Cells K} (hp : total p=1) :
    fill (row p) (col p) (p 0) = p := by
  rw [sum4] at hp
  funext i
  fin_cases i <;> simp [fill,row,col]
  linear_combination -hp

def rootsEquiv (d : K) (u : Cells K) (ht : total u ≠ 0) :
    {t // root d (row u/total u) (col u/total u) t} ≃
    {p // openPoint d p ∧ crit d u p} where
  toFun t := by
    have h := fill_iff.mpr t.property
    refine ⟨_,h,(critical_iff h u).mpr ?_⟩
    unfold matchMargins
    rw [(fill_margins ..).1,(fill_margins ..).2]
    constructor <;> field_simp
  invFun p := by
    have h := (critical_iff p.property.1 u).mp p.property.2
    refine ⟨p.val 0,fill_iff.mp ?_⟩
    rw [h.1,h.2,mul_div_cancel_left₀ _ ht,mul_div_cancel_left₀ _ ht,recover p.property.1.2.1]
    exact p.property.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    change fill (row u/total u) (col u/total u) (p.val 0) = p.val
    have h := (critical_iff p.property.1 u).mp p.property.2
    rw [h.1,h.2,mul_div_cancel_left₀ _ ht,mul_div_cancel_left₀ _ ht,recover p.property.1.2.1]

def spans (p v : Cells K) : Prop :=
  v = (v 2/p 2) • p + (v 1/p 1-v 2/p 2) • ![p 0,p 1,0,0] +
    (v 3/p 3-v 2/p 2) • ![p 0,0,0,p 3]

theorem tangent_span {d : K} {p : Cells K} (hp : openPoint d p) (v : Cells K)
    (hv : tangent d p v) : spans p v := by
  have h0 := hp.2.2 0
  have h1 := hp.2.2 1
  have h2 := hp.2.2 2
  have h3 := hp.2.2 3
  have e := (logTangent hp v).mp hv
  unfold spans
  funext i
  fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul] <;> norm_num
  all_goals solve | (field_simp; ring) | (field_simp at e ⊢; linear_combination e) | field_simp

end Table
open Table

theorem R14_SCORE {K : Type*} [Field K] (d : K) (u : Cells K) :
    (∀ p, openPoint d p → ∀ v, tangent d p v → spans p v) ∧
    (∀ p, openPoint d p → (crit d u p ↔ matchMargins u p)) ∧
    (total u ≠ 0 → Nonempty ({t // root d (row u/total u) (col u/total u) t} ≃
     {p // openPoint d p ∧ crit d u p})) :=
  ⟨fun _ h => tangent_span h,fun _ h => critical_iff h u,fun ht => ⟨rootsEquiv d u ht⟩⟩

end Wach

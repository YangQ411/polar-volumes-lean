import Wach.R15_IMAGE
import Wach.WGeometry

noncomputable section
namespace Wach
open Table
namespace Frame
variable {K : Type*} [Field K] (P : Frame K 4)

def ray (z d : Pt K) (t : K) : Pt K := (z.1+t*d.1,z.2+t*d.2)

def along (z d : Pt K) (i : Fin 4) (t : K) (j : Fin 4) :=
  P.k j *
    (if j=i ∨ j=i+2 then dot (P.w (j+2)) d * P.slack (ray z d t) (j+3)
      else P.slack (ray z d t) (j+2) * dot (P.w (j+3)) d)

theorem radial (z d : Pt K) (i : Fin 4)
    (a : P.slack z i=0) (b : P.slack z (i+2)=0) (t : K) (j : Fin 4) :
    P.Ai (ray z d t) j=t*P.along z d i t j := by
  have l (k : Fin 4) (e : P.slack z k=0) :
      P.slack (ray z d t) k = t*dot (P.w k) d := by
    unfold slack dot at e ⊢
    unfold ray
    dsimp
    linear_combination e
  rw [fourAi,along]
  split
  next h =>
    have he : j+2=i ∨ j+2=i+2 := by
      rcases h with e|e <;> rw [e] <;> fin_cases i <;> decide
    rw [l (j+2) (by rcases he with h'|h' <;> rw [h'] <;> assumption)]
    ring
  next h =>
    have he : j+3=i ∨ j+3=i+2 := by
      fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (h (by decide))
    rw [l (j+3) (by rcases he with h'|h' <;> rw [h'] <;> assumption)]
    ring

theorem dir_exists (i : Fin 4) (hd : det (P.w i) (P.w (i+2)) ≠ 0) (u v : K) :
    ∃ d, dot (P.w i) d=u ∧ dot (P.w (i+2)) d=v := by
  let a := P.w i
  let b := P.w (i+2)
  change det a b ≠ 0 at hd
  refine ⟨((b.2*u-a.2*v)/det a b,(a.1*v-b.1*u)/det a b),?_⟩
  change dot a _=u ∧ dot b _=v
  unfold dot
  dsimp only
  constructor <;> field_simp <;> unfold det <;> ring

theorem direction (h : P.Proper) (i : Fin 4) (p : Cells K) (hp : P.deleted i p) :
    ∃ d, d ≠ 0 ∧ P.along (P.bary p) d i 0=p ∧
      ∀ t j, P.Ai (ray (P.bary p) d t) j=t*P.along (P.bary p) d i t j := by
  let z := P.bary p
  have ha : P.slack z i=0 := hp.2
  have hb : P.slack z (i+2)=0 := (P.oppDeleted h hp).2
  have h3 : P.slack z (i+3) ≠ 0 := by
    intro he
    obtain ⟨a,b⟩ := P.cramer h.1 z (i+3)
    rw [show i+3+1=i by fin_cases i <;> decide,ha,he] at a b
    have h0 := h.2.2.1 (i+3)
    simp [h0,sub_eq_zero] at a b
    have e : P.v (i+3)=z := Prod.ext a b
    have hn := h.2.2.2.1 (i+2)
    unfold H at hn
    rw [show i+2+1=i+3 by fin_cases i <;> decide,e] at hn
    exact hn hb
  obtain ⟨d,u,v⟩ := P.dir_exists i (P.parallelEmpty h hp)
      (p (i+1)/(P.k (i+1)*P.slack z (i+3))) (p i/(P.k i*P.slack z (i+3)))
  have k0 := h.2.2.1 i
  have k1 := h.2.2.1 (i+1)
  refine ⟨d,?_,?_,P.radial z d i ha hb⟩
  · intro he
    apply div_ne_zero (hp.1.2.2 i) (mul_ne_zero k0 h3)
    rw [← v,he]
    simp [dot]
  have f := P.residual h.1 h.2.2.1 hp.1 (i+1)
  have g := P.residual h.1 h.2.2.1 hp.1 (i+3)
  rw [show i+1+2=i+3 by fin_cases i <;> decide,show i+1+1=i+2 by fin_cases i <;> decide] at f
  rw [show i+3+2=i+1 by fin_cases i <;> decide,show i+3+1=i by fin_cases i <;> decide] at g
  change P.along z d i 0=p
  apply eqRot i <;>
    simp [along,show ray z d 0=z by simp [ray],
      show i+1+2=i+3 by fin_cases i <;> decide,
      show i+1+3=i by fin_cases i <;> decide,
      show i+2+2=i by fin_cases i <;> decide,
      show i+2+3=i+1 by fin_cases i <;> decide,
      show i+3+2=i+1 by fin_cases i <;> decide,
      show i+3+3=i+2 by fin_cases i <;> decide,
      show i+1 ≠ i by fin_cases i <;> decide,show i+3 ≠ i by fin_cases i <;> decide,
      u,v] <;> field_simp
  all_goals unfold z
  all_goals first | linear_combination -f | linear_combination g

end Frame
open Witness
theorem R15_EXCEPTIONAL {K : Type*} [Field K] [CharZero K] (P : Frame K 4)
    (h : P.Proper) :
    (∀ i p, P.deleted i p ↔ det (P.w i) (P.w (i+2)) ≠ 0 ∧
      ∃ t, t ≠ 0 ∧ 1-t ≠ 0 ∧ p=P.pairLine i t) ∧
    (∀ p, P.deleted 0 p → P.deleted 1 p → False) ∧
    (∀ i p, P.deleted i p →
      P.slack (P.bary p) (i+2)=0 ∧
      ∃ d, d ≠ 0 ∧ P.along (P.bary p) d i 0=p ∧
        ∀ t j, P.Ai (Frame.ray (P.bary p) d t) j=t*P.along (P.bary p) d i t j) ∧
    Omitted (![-8,10,-2,1] : Cells K) (5,0) 1 ∧
    Omitted (![-4,20/3,-8/3,1] : Cells K) (-1/3,-2/3) 0 :=
  ⟨P.deleted_iff h,fun _ => P.disjointLines h,fun i p e => ⟨(P.oppDeleted h e).2,
    P.direction h i p e⟩,missing K⟩
end Wach

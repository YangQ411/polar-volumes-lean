import Wach.LengthChart
import Wach.LengthClear
import Wach.R15_EXCEPTIONAL

noncomputable section
namespace Wach.Frame
variable {K : Type*} [Field K] (P : Frame K 4)
def area0 := P.beta 0*P.slack (P.crossing 0 1) 2
def areaU := P.alpha 0 + P.beta 0*P.du 0 1 2
def areaV := P.beta 0*P.dv 0 1 2
def chH := 1/P.area0
def chI := -P.areaU/(P.alpha 0*P.area0)
def chJ := -P.areaV/(P.alpha 1*P.area0)
def Hline (s t : K) := P.chH + P.chI*s + P.chJ*t
def ns (x : Pt K) := P.alpha 0*P.slack x 0
def nt (x : Pt K) := P.alpha 1*P.slack x 1
def proj (x : Pt K) : Pt K := (P.ns x / P.A x,P.nt x / P.A x)
def chartUnit (s t : K) : Prop :=
  s ≠ 0 ∧ s ≠ 1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ P.Hline s t ≠ 0

theorem area0_ne (h : P.Proper) : P.area0 ≠ 0 := by
  have hd : det (P.w 0) (P.w 1) ≠ 0 := P.neighbor_det h 0
  obtain ⟨a,b⟩ := P.slack_inv hd 0 0
  exact mul_ne_zero (P.coefficients_ne h 0).2
    (P.noTriple h 0 (P.crossing 0 1) a b).1

theorem affine_A (h : P.Proper) (x : Pt K) :
    P.A x=P.area0+P.areaU*P.slack x 0+P.areaV*P.slack x 1 := by
  have hd : det (P.w 0) (P.w 1) ≠ 0 := P.neighbor_det h 0
  have e := P.slack_affine hd 2 (P.slack x 0) (P.slack x 1)
  rw [P.inv_slack hd] at e
  rw [P.decomposeA h.1 x 0,show (0:Fin 4)+2=2 by decide,e]
  unfold area0 areaU areaV
  ring

theorem scalar_h (h : P.Proper) (x : Pt K) :
    P.chH*P.A x+P.chI*P.ns x+P.chJ*P.nt x=1 := by
  have a := P.area0_ne h
  have b := (P.coefficients_ne h 0).1
  have c := (P.coefficients_ne h 1).1
  unfold chH chI chJ ns nt
  rw [P.affine_A h]
  field_simp
  <;> ring

theorem coord_h (h : P.Proper) (x : Pt K) (hn : P.A x ≠ 0) :
    P.Hline (P.proj x).1 (P.proj x).2 = 1/P.A x := by
  unfold Hline proj
  dsimp only
  field_simp
  exact P.scalar_h h x

theorem unit_proj (h : P.Proper) {x : Pt K} (hx : P.Valid x) :
    P.chartUnit (P.proj x).1 (P.proj x).2 := by
  have hn := hx.2
  have e (i : Fin 4) : P.alpha i*P.slack x i/P.A x ≠ 1 := by
    intro he
    have a := (div_eq_iff hn).mp he
    rw [one_mul,P.decomposeA h.1 x i] at a
    exact mul_ne_zero (P.coefficients_ne h i).2 (hx.1 (i+2)) (by linear_combination -a)
  exact ⟨div_ne_zero (mul_ne_zero (P.coefficients_ne h 0).1 (hx.1 0)) hn,e 0,
    div_ne_zero (mul_ne_zero (P.coefficients_ne h 1).1 (hx.1 1)) hn,e 1,
    by rw [P.coord_h h x hn]; exact one_div_ne_zero hn⟩

def liftPt (s t : K) := P.atSlacks 0 1 (s/P.Hline s t/P.alpha 0) (t/P.Hline s t/P.alpha 1)
theorem lift_proj (h : P.Proper) {x : Pt K} (hx : P.Valid x) :
    P.liftPt (P.proj x).1 (P.proj x).2=x := by
  have hd : det (P.w 0) (P.w 1) ≠ 0 := P.neighbor_det h 0
  unfold liftPt
  rw [P.coord_h h x hx.2]
  refine Eq.trans ?_ (P.inv_slack hd x)
  have h0 := (P.coefficients_ne h 0).1
  have h1 := (P.coefficients_ne h 1).1
  have hn := hx.2
  unfold proj ns nt
  dsimp only
  congr 1 <;> field_simp

theorem chart_dA [CharZero K] (h : P.Proper) (x d : Pt K) :
    P.chH*P.dA x d + P.chI*(P.alpha 0*dot (P.w 0) d) +
      P.chJ*(P.alpha 1*dot (P.w 1) d)=0 := by
  have a := P.scalar_h h (x+d)
  have b := P.scalar_h h x
  rw [P.dA_eq h x d 0]
  rw [P.decomposeA h.1 (x+d) 0] at a
  rw [P.decomposeA h.1 x 0] at b
  simp only [ns,nt,slack,dot,Prod.fst_add,Prod.snd_add] at a b ⊢
  linear_combination a-b

theorem proj_lift (h : P.Proper) {s t : K} (hu : P.chartUnit s t) :
    P.Valid (P.liftPt s t) ∧ P.proj (P.liftPt s t) = (s,t) := by
  let x := P.liftPt s t
  have hd : det (P.w 0) (P.w 1) ≠ 0 := P.neighbor_det h 0
  obtain ⟨hs,hs',ht,ht',hl⟩ := hu
  have us := (P.slack_inv hd (s/P.Hline s t/P.alpha 0) (t/P.Hline s t/P.alpha 1))
  have es : P.ns x=s/P.Hline s t := by
    change P.alpha 0*P.slack (P.liftPt s t) 0=_
    unfold liftPt
    rw [us.1]
    have ha := (P.coefficients_ne h 0).1
    field_simp
  have et : P.nt x=t/P.Hline s t := by
    change P.alpha 1*P.slack (P.liftPt s t) 1=_
    unfold liftPt
    rw [us.2]
    have ha := (P.coefficients_ne h 1).1
    field_simp
  have ha := P.scalar_h h x
  rw [es,et] at ha
  have hh : P.chH ≠ 0 := one_div_ne_zero (P.area0_ne h)
  have ex : P.A x = 1/P.Hline s t := by
    apply mul_left_cancel₀ hh
    rw [mul_one_div,eq_div_iff hl]
    field_simp at ha
    unfold Hline at ha ⊢
    linear_combination ha
  have hn : P.A x ≠ 0 := by rw [ex]; exact one_div_ne_zero hl
  have e : P.proj x=(s,t) := by
    unfold proj
    rw [es,et,ex]
    apply Prod.ext <;> dsimp <;> field_simp
  have m (i : Fin 4) (r : K) (hr : r ≠ 1) (eq : P.alpha i*P.slack x i / P.A x=r) :
      P.slack x (i+2) ≠ 0 := by
    intro z
    have g := P.decomposeA h.1 x i
    rw [z,mul_zero,add_zero] at g
    apply hr
    rw [← eq,← g,div_self hn]
  refine ⟨⟨?_,hn⟩,e⟩
  have h0 : P.slack x 0 ≠ 0 := right_ne_zero_of_mul
    (show P.ns x ≠ 0 by rw [es]; exact div_ne_zero hs hl)
  have h1 : P.slack x 1 ≠ 0 := right_ne_zero_of_mul
    (show P.nt x ≠ 0 by rw [et]; exact div_ne_zero ht hl)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact m 0 s hs' (congrArg Prod.fst e)
  · exact m 1 t ht' (congrArg Prod.snd e)
end Wach.Frame

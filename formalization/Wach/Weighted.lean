import Wach.Change
import Wach.QuarticChart
noncomputable section
namespace Wach.Frame
open Quartic
variable {K : Type*} [Field K] [CharZero K] (P : Frame K 4)

def ds (x d : Pt K) := P.alpha 0*dot (P.w 0) d - (P.proj x).1*P.dA x d
def dt (x d : Pt K) := P.alpha 1*dot (P.w 1) d - (P.proj x).2*P.dA x d

theorem tangentRel (h : P.Proper) (x d : Pt K) :
    P.Hline (P.proj x).1 (P.proj x).2 * P.dA x d +
    P.chI*P.ds x d + P.chJ*P.dt x d = 0 := by
  unfold ds dt Hline
  linear_combination P.chart_dA h x d

theorem tangentOnto (h : P.Proper) (x : Pt K) (hx : P.Valid x) (u v : K) :
    ∃ d, P.ds x d=u ∧ P.dt x d=v := by
  let s := (P.proj x).1
  let t := (P.proj x).2
  let r := -(P.chI*u+P.chJ*v)/P.Hline s t
  have hg : P.Hline s t ≠ 0 := (P.unit_proj h hx).2.2.2.2
  have e : P.Hline s t*r + P.chI*u+P.chJ*v=0 := by
    unfold r
    field_simp
    <;> ring
  have hdet : det (P.w 0) (P.w 1) ≠ 0 := P.neighbor_det h 0
  let d := P.atSlacks 0 1 (P.c 0+(u+s*r)/P.alpha 0) (P.c 1+(v+t*r)/P.alpha 1)
  obtain ⟨a,b⟩ := P.slack_inv hdet (P.c 0+(u+s*r)/P.alpha 0) (P.c 1+(v+t*r)/P.alpha 1)
  unfold slack at a b
  have m : P.alpha 0 * dot (P.w 0) d=u+s*r := by
    rw [show dot (P.w 0) d = _ from add_left_cancel a]
    have := (P.coefficients_ne h 0).1
    field_simp
  have n : P.alpha 1 * dot (P.w 1) d=v+t*r := by
    rw [show dot (P.w 1) d = _ from add_left_cancel b]
    have := (P.coefficients_ne h 1).1
    field_simp
  have z : P.dA x d=r := by
    apply mul_left_cancel₀ (show P.chH ≠ 0 from one_div_ne_zero (P.area0_ne h))
    have g := P.chart_dA h x d
    rw [m,n] at g
    unfold Hline at e
    linear_combination g-e
  refine ⟨d,?_,?_⟩
  · unfold ds
    rw [m,z]
    unfold s
    ring
  · unfold dt
    rw [n,z]
    unfold t
    ring

theorem dg_proj (h : P.Proper) (x d : Pt K) (hx : P.Valid x) (i : Fin 4) :
    let s := P.alpha i*P.slack x i / P.A x
    let u := P.alpha i*dot (P.w i) d - s*P.dA x d
    P.A x*P.dg x d i=P.dA x d+u/s ∧
    P.A x*P.dg x d (i+2)=P.dA x d+u/(s-1) := by
  intro s u
  have a := (P.coefficients_ne h i).1
  have b := (P.coefficients_ne h i).2
  have g := hx.1 i
  have k := hx.1 (i+2)
  have an := hx.2
  have es : s-1= -P.beta i*P.slack x (i+2)/P.A x := by
    unfold s
    field_simp
    linear_combination -P.decomposeA h.1 x i
  constructor
  · unfold u s dg
    field_simp
    <;> ring
  · rw [es]
    unfold u s dg
    field_simp
    rw [P.dA_eq h x d i,P.decomposeA h.1 x i]
    ring

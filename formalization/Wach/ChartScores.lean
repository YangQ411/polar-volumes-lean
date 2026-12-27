import Wach.Weighted
import Wach.Quartic

noncomputable section
namespace Wach.Frame
open Quartic
variable {K : Type*} [Field K] [CharZero K] (P : Frame K 4)
set_option maxHeartbeats 2400000

theorem coeff_formula (q a b c d h i j s t r u v : K)
    (hs : s ≠ 0) (hs' : s ≠ 1) (ht : t ≠ 0) (ht' : t ≠ 1)
    (hh : h+i*s+j*t ≠ 0) (he : (h+i*s+j*t)*r+i*u+j*v=0) :
    (h+i*s+j*t)*(q*r-(a*(r+u/s)+c*(r+v/t)+b*(r+u/(s-1))+d*(r+v/(t-1)))) =
    F q a b c d h i j s t*(u/(s*(s-1))) + G q a b c d h i j s t*(v/(t*(t-1))) := by
  have hs1 := sub_ne_zero.mpr hs'
  have ht1 := sub_ne_zero.mpr ht'
  have er : r = -(i*u+j*v)/(h+i*s+j*t) := by
    rw [eq_div_iff hh]
    linear_combination he
  rw [er]
  unfold F G m
  field_simp
  ring

def validZeros (w : Residues K) : Set (Pt K) :=
  {x | P.Valid x ∧ ∀ d, P.weighted w x d=0}

def rect (w : Residues K) :=
  points w.1 (w.2 0) (w.2 2) (w.2 1) (w.2 3) P.chH P.chI P.chJ

theorem zero_iff (h : P.Proper) (w : Residues K) (x : Pt K) (hx : P.Valid x) :
    (∀ d, P.weighted w x d=0) ↔ P.proj x ∈ P.rect w := by
  let s := (P.proj x).1
  let t := (P.proj x).2
  let f := F w.1 (w.2 0) (w.2 2) (w.2 1) (w.2 3) P.chH P.chI P.chJ s t
  let g := G w.1 (w.2 0) (w.2 2) (w.2 1) (w.2 3) P.chH P.chI P.chJ s t
  obtain ⟨hs,hs',ht,ht',hl⟩ := P.unit_proj h hx
  have form (d : Pt K) : P.Hline s t * (P.A x*P.weighted w x d) =
      f * (P.ds x d/(s*(s-1))) + g * (P.dt x d/(t*(t-1))) := by
    have e : P.A x*P.weighted w x d =
        w.1*P.dA x d - (w.2 0*(P.dA x d+P.ds x d/s)+w.2 1*(P.dA x d+P.dt x d/t)+
        w.2 2*(P.dA x d+P.ds x d/(s-1))+w.2 3*(P.dA x d+P.dt x d/(t-1))) := by
      obtain ⟨a,b⟩ := P.dg_proj h x d hx 0
      obtain ⟨c,e⟩ := P.dg_proj h x d hx 1
      have l : P.A x*(P.dA x d/P.A x) = P.dA x d := by have := hx.2; field_simp
      unfold weighted
      rw [Fin.sum_univ_four]
      unfold ds dt s t proj ns nt
      dsimp only
      norm_num at a b c e
      linear_combination w.1*l - w.2 0*a - w.2 1*c - w.2 2*b - w.2 3*e
    rw [e]
    exact coeff_formula _ _ _ _ _ _ _ _ _ _ _ _ _ hs hs' ht ht' hl (P.tangentRel h x d)
  change _ ↔ f=0 ∧ g=0
  constructor
  · intro crit
    obtain ⟨d,a,b⟩ := P.tangentOnto h x hx (s*(s-1)) 0
    obtain ⟨e,c,r⟩ := P.tangentOnto h x hx 0 (t*(t-1))
    have ss : s*(s-1) ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr hs')
    have tt : t*(t-1) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr ht')
    exact ⟨by simpa [crit,a,b,ss] using (form d).symm,
      by simpa [crit,c,r,tt] using (form e).symm⟩
  · rintro ⟨a,b⟩ d
    have e := form d
    rw [a,b,zero_mul,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hl)).resolve_left hx.2

def fourTest (w : Residues K) :=
  test w.1 (w.2 0) (w.2 2) (w.2 1) (w.2 3) P.chH P.chI P.chJ

def simpleAt (w : Residues K) (x : Pt K) :=
  jac w.1 (w.2 0) (w.2 2) (w.2 1) (w.2 3) P.chH P.chI P.chJ (P.proj x).1 (P.proj x).2 ≠ 0

theorem chartCount [IsAlgClosed K] (h : P.Proper) (w : Residues K) (hw : P.fourTest w ≠ 0) :
    (P.validZeros w).encard = 4 ∧ ∀ x ∈ P.validZeros w, P.simpleAt w x := by
  obtain ⟨e,g⟩ := result w.1 (w.2 0) (w.2 2) (w.2 1) (w.2 3) P.chH P.chI P.chJ hw
  have units (y : Pt K) (hy : y ∈ P.rect w) : P.chartUnit y.1 y.2 := by
    obtain ⟨a,b,c,d,f,_⟩ := g _ _ hy.1 hy.2
    exact ⟨a,b,c,d,f⟩
  have mapZero (y : Pt K) (hy : y ∈ P.rect w) : P.liftPt y.1 y.2 ∈ P.validZeros w := by
    obtain ⟨a,b⟩ := P.proj_lift h (units y hy)
    refine ⟨a,(P.zero_iff h w _ a).mpr ?_⟩
    rw [b]
    exact hy
  have a (x : Pt K) (hx : x ∈ P.validZeros w) : P.proj x ∈ P.rect w :=
    (P.zero_iff h w x hx.1).mp hx.2
  let eq : ↥(P.validZeros w) ≃ ↥(P.rect w) :=
    { toFun := fun x => ⟨P.proj x.val,a _ x.property⟩
      invFun := fun y => ⟨P.liftPt y.val.1 y.val.2,mapZero _ y.property⟩
      left_inv := fun x => Subtype.ext (P.lift_proj h x.property.1)
      right_inv := fun y => Subtype.ext (P.proj_lift h (units _ y.property)).2 }
  refine ⟨(ENat.card_congr eq).trans e,fun x hx => ?_⟩
  have z := a x hx
  exact (g _ _ z.1 z.2).2.2.2.2.2
end Wach.Frame

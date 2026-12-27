import Results.EExpoR
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open Transverse.Label

def density (a : LiftDomain v z s) (F : Fan ι) (k : Plane → Plane) (w : Z) :=
  let q := liftPoint a.T a.q₀ w
  let r := R a F k (y w)
  (linearPart a.T).det^2 * 81 * (∏ l ∈ rest a.i a.j, ℓ v z q l) /
    (Weight.disc v F z (fderiv ℝ k) q *
      Real.exp (1 + r 0) * Real.exp (1 + r 1))

theorem density_pos (a : LiftDomain v z s) {k : Plane → Plane}
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (w : Z) (hw : y w ∈ a.D) : 0 < density a F k w := by
  let q := liftPoint a.T a.q₀ w
  have hq : q ∈ body v z := a.patch.mem ⟨hw,y_quadrant w⟩
  have hm := hd q hq
  have ht : (linearPart a.T).det ≠ 0 := (linearPart_unit a.T).ne_zero
  have hp : 0 < ∏ l ∈ rest a.i a.j, ℓ v z q l := Finset.prod_pos fun l hl =>
    mul_pos (by norm_num) (a.patch.restPos _ ⟨hw,y_quadrant _⟩ l hl)
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero ht) (by norm_num)) hp)
    (mul_pos (mul_pos hm (Real.exp_pos _)) (Real.exp_pos _))

theorem density_smooth (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) {k : Plane → Plane}
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (w : Z) (hw : y w ∈ a.D) : ContDiffAt ℝ ∞ (density a F k) w := by
  let q := liftPoint a.T a.q₀
  have hq : q w ∈ body v z := a.patch.mem ⟨hw,y_quadrant _⟩
  have hm := hd _ hq
  have hB := (inv_smooth v F z k (dk _ hq) hm).1.comp w (lift_smooth a.T a.q₀).contDiffAt
  have he := contDiffAt_pi.mp ((R_spec hv dk a (x:=y w) ⟨hw,y_quadrant _⟩).1.comp w
    y_smooth.contDiffAt)
  have hP : ContDiffAt ℝ ∞ (fun x => ∏ l ∈ rest a.i a.j, ℓ v z (q x) l) w :=
    contDiffAt_prod (f:=fun l x => ℓ v z (q x) l) fun l _ => (smooth ⟨_,label_poly v z l⟩).contDiffAt.comp w
      (lift_smooth a.T a.q₀).contDiffAt
  refine (contDiffAt_const.mul hP).div
    ((hB.mul (contDiffAt_const.add (he 0)).exp).mul (contDiffAt_const.add (he 1)).exp) ?_
  exact mul_ne_zero (mul_ne_zero hm.ne' (Real.exp_pos _).ne') (Real.exp_pos _).ne'

#print axioms density_pos
#print axioms density_smooth
end Expo
end PolarVolumes.LocalLift

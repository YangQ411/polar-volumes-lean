import Results.EGeoRefForce
import Results.OpenPullback
import Results.CMoveEnergy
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


open Sobolev.Dirichlet

def scale (R : Plane → Plane) (w : Z) (i : Fin 2) :=
  Real.exp ((1 + R (y w) i)/2) / 2

def coord (R : Plane → Plane) (w : Z) : Z := fun i => scale R w i • w i

theorem scale_pos (R : Plane → Plane) (w : Z) (i : Fin 2) :
    0 < scale R w i := by unfold scale; positivity

theorem coord_radius (R : Plane → Plane) (w : Z) (i : Fin 2) :
    ‖coord R w i‖^2 = y w i * Real.exp (1 + R (y w) i) := by
  rw [coord,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos R w i)]
  unfold scale y radius
  rw [mul_pow,div_pow,← Real.exp_nat_mul]
  norm_num
  ring_nf

theorem coord_smooth {R : Plane → Plane} {w : Z} (hr : ContDiffAt ℝ ∞ R (y w)) :
    ContDiffAt ℝ ∞ (coord R) w := by
  apply contDiffAt_pi.mpr
  intro i
  have e := (contDiffAt_pi.mp (hr.comp w y_smooth.contDiffAt)) i
  have h : ContDiffAt ℝ ∞ (fun x => scale R x i) w :=
    (((contDiffAt_const.add e).div_const 2).exp).div_const 2
  exact h.smul (contDiffAt_pi.mp (contDiffAt_id (𝕜:=ℝ) (x:=w) (n:=∞)) i)

theorem scale_deriv {R : Plane → Plane} {w : Z} (hr : ContDiffAt ℝ ∞ R (y w))
    (i : Fin 2) (h : Z) :
    fderiv ℝ (fun x => scale R x i) w h =
      scale R w i / 2 * (dualMatrix R (y w) *ᵥ (L w *ᵥ realVec h)) i := by
  let D := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ)
  have hw := ((hr.differentiableAt (by simp)).hasFDerivAt.comp w
    (y_smooth.differentiable (by simp) w).hasFDerivAt)
  have hs := (((D.hasFDerivAt.comp w hw).const_add (1:ℝ)).mul_const (2:ℝ)⁻¹).exp.mul_const (2:ℝ)⁻¹
  have e : fderiv ℝ y w h = L w *ᵥ realVec h := by
    funext j; rw [y_derivative,L_action]
  rw [dualMatrix,LinearMap.toMatrix'_mulVec,← e]
  unfold scale
  have h₁ := DFunLike.congr_fun hs.fderiv h
  simp [D,div_eq_mul_inv] at h₁ ⊢
  rw [h₁]
  ring

#print axioms coord_radius
#print axioms coord_smooth
#print axioms scale_deriv
end Expo
end PolarVolumes.LocalLift

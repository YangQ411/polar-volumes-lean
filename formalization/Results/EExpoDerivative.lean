import Results.EExpoScale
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

theorem coord_real (R : Plane → Plane) (w : Z) (u : Idx) :
    rv u (coord R w) = scale R w u.1 * rv u w := by
  rw [rv_eq,rv_eq]
  by_cases h : u.2 = 0 <;> simp [coord,realVec,h]

theorem coord_deriv {R : Plane → Plane} {w : Z} (hr : ContDiffAt ℝ ∞ R (y w))
    (h : Z) (u : Idx) :
    realVec (fderiv ℝ (coord R) w h) u =
      scale R w u.1 * (block (L w) (dualMatrix R (y w)) *ᵥ realVec h) u := by
  have hw := ((rv u).hasFDerivAt.comp w
    ((coord_smooth hr).differentiableAt (by simp)).hasFDerivAt)
  have hs : ContDiffAt ℝ ∞ (fun x => scale R x u.1) w := by
    have e := (contDiffAt_pi.mp (hr.comp w y_smooth.contDiffAt)) u.1
    exact (((contDiffAt_const.add e).div_const 2).exp).div_const 2
  have hu := ((hs.differentiableAt (by simp)).hasFDerivAt.fun_mul (rv u).hasFDerivAt)
  rw [show rv u ∘ coord R = fun x => scale R x u.1 * rv u x from funext fun x => coord_real _ _ _] at hw
  have eq := DFunLike.congr_fun (hw.unique hu) h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,smul_apply,smul_eq_mul,
    scale_deriv hr,rv_eq] at eq
  rw [eq,block,Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have he (b : Plane) : ((L w)ᵀ *ᵥ b) u = realVec w u / 2 * b u.1 := by
    simp [Matrix.mulVec,dotProduct,L,ite_mul]
  rw [Pi.add_apply,he]
  ring

theorem coord_invertible {R : Plane → Plane} {w : Z} (hr : ContDiffAt ℝ ∞ R (y w))
    (hp : (block (L w) (dualMatrix R (y w))).PosDef) :
    (fderiv ℝ (coord R) w).IsInvertible := by
  let D := fderiv ℝ (coord R) w
  have hi : Function.Injective D.toLinearMap := by
    intro a b he
    have e : realVec a = realVec b := by
      apply Matrix.mulVec_injective_of_det_ne_zero hp.det_pos.ne'
      funext u
      apply mul_left_cancel₀ (scale_pos R w u.1).ne'
      rw [← coord_deriv hr,← coord_deriv hr]
      exact congrArg (fun x => realVec x u) he
    rw [decompose a,decompose b,e]
  have h := LinearMap.injective_iff_surjective.mp hi
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hi,h⟩).toContinuousLinearEquiv,rfl⟩

#print axioms coord_deriv
#print axioms coord_invertible
end Expo
end PolarVolumes.LocalLift

import Results.EHermitianLog
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Expo
open Sobolev.Dirichlet

def curvature (w : Z) (u v : Idx) :=
  ((2 * (if u = v then 1 else 0)) * radiusSq v.1 w -
    2 * rv v w * (if u.1 = v.1 then 2 * rv u w else 0)) / radiusSq v.1 w ^ 2

theorem coeff_deriv {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) (u v : Idx) :
    fderiv ℝ (fun x => coeff x v) w (axis u) = curvature w u v := by
  have hr := ((radius_smooth v.1).differentiable (by simp) w).hasFDerivAt
  have hn : radiusSq v.1 w ≠ 0 := (hw v.1).ne'
  have hd := (((rv v).hasFDerivAt (x:=w)).const_mul 2).mul
    ((hasDerivAt_inv hn).comp_hasFDerivAt w hr)
  change fderiv ℝ (fun z => 2 * rv v z / radiusSq v.1 z) w _ = _
  simp only [div_eq_mul_inv]
  have he := hd.fderiv
  simp only [Pi.mul_def,Function.comp_def] at he
  rw [he]
  simp only [curvature,radius_deriv,rv_axis,add_apply,smul_apply,smul_eq_mul]
  split_ifs <;> field_simp <;> ring

theorem tau_hess {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) (u v : Idx) :
    fderiv ℝ (fderiv ℝ tau) w (axis u) (axis v) = curvature w u v • basis2 v.1 := by
  have hnear : (fun y => fderiv ℝ tau y (axis v)) =ᶠ[𝓝 w]
      (fun y => coeff y v • basis2 v.1) := by
    have hp : ∀ᶠ y in 𝓝 w, ∀ i, 0 < radiusSq i y :=
      eventually_all.mpr fun i => (radius_smooth i).continuous.continuousAt.eventually
        (lt_mem_nhds (show 0 < radiusSq i w from hw i))
    exact hp.mono fun y hy => tau_deriv hy v
  have hd := ((tau_smooth hw).fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun y => coeff y v) w := by
    simp only [coeff,div_eq_mul_inv]
    exact (((rv v).hasFDerivAt (x:=w)).const_mul 2).differentiableAt.mul
      ((hasDerivAt_inv (show radiusSq v.1 w ≠ 0 from (hw v.1).ne')).comp_hasFDerivAt w
        ((radius_smooth v.1).differentiable (by simp) w).hasFDerivAt).differentiableAt
  have he := congrArg (fun L : Z →L[ℝ] Plane => L (axis u)) (hnear.fderiv_eq (𝕜:=ℝ))
  rw [fderiv_clm_apply hd (differentiableAt_const (axis v)),
    (hc.hasFDerivAt.smul_const (basis2 v.1)).fderiv] at he
  simpa [coeff_deriv hw] using he

theorem tau_harmonic {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) (i : Fin 2) :
    curvature w (i,0) (i,0) + curvature w (i,1) (i,1) = 0 ∧
    coeff w (i,0)^2 + coeff w (i,1)^2 = 4 / radiusSq i w := by
  have hn : radiusSq i w ≠ 0 := (hw i).ne'
  simp only [curvature,coeff,ite_true]
  constructor <;> field_simp <;> rw [radius_rw] <;> ring

#print axioms tau_hess
#print axioms tau_harmonic
end Expo
end PolarVolumes.LocalLift

import Results.EExpoScale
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

def tau (w : Z) : Plane := fun i => Real.log (‖w i‖^2)

def radiusSq (i : Fin 2) (w : Z) := ‖w i‖^2

lemma radius_rw (i : Fin 2) (w : Z) :
    radiusSq i w = rv (i,0) w ^ 2 + rv (i,1) w ^ 2 := by
  rw [radiusSq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [rv_eq,realVec,pow_two]

theorem radius_smooth (i : Fin 2) : ContDiff ℝ ∞ (radiusSq i) := by
  rw [show radiusSq i = _ from funext (radius_rw i)]
  exact ((rv (i,0)).contDiff.pow 2).add ((rv (i,1)).contDiff.pow 2)

theorem tau_smooth {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) : ContDiffAt ℝ ∞ tau w := by
  apply contDiffAt_pi.mpr
  intro i
  exact (radius_smooth i).contDiffAt.log (hw i).ne'

def coeff (w : Z) (u : Idx) := 2 * rv u w / radiusSq u.1 w

def basis2 (i : Fin 2) : Plane := Pi.single i 1

theorem rv_axis (u v : Idx) : rv u (axis v) = if v = u then (1:ℝ) else 0 := by
  simp [rv_eq,axis_single,Pi.single_apply,eq_comm]

lemma radius_deriv (i : Fin 2) (w : Z) (u : Idx) :
    fderiv ℝ (radiusSq i) w (axis u) =
      if u.1 = i then 2 * rv u w else 0 := by
  have hd := (((rv (i,0)).hasFDerivAt (x:=w)).pow 2).add
    (((rv (i,1)).hasFDerivAt (x:=w)).pow 2)
  rw [show radiusSq i = (fun w => rv (i,0) w ^ 2) + (fun w => rv (i,1) w ^ 2) from funext (radius_rw i),hd.fderiv]
  rcases u with ⟨j,t⟩
  by_cases hj : j = i
  · subst j
    fin_cases t <;> simp [rv_axis]
  · simp [rv_axis,hj]

theorem tau_deriv {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) (u : Idx) :
    fderiv ℝ tau w (axis u) = coeff w u • basis2 u.1 := by
  have h (i : Fin 2) := ((radius_smooth i).differentiable (by simp) w).hasFDerivAt.log
    (show radiusSq i w ≠ 0 from (hw i).ne')
  have hd := hasFDerivAt_pi.mpr h
  change fderiv ℝ (fun w i => Real.log (radiusSq i w)) w (axis u) = _
  rw [hd.fderiv]
  funext i
  simp [coeff,basis2,Pi.single_apply,radius_deriv,div_eq_mul_inv,mul_comm,eq_comm]
  <;> split <;> simp_all

#print axioms tau_deriv
end Expo
end PolarVolumes.LocalLift

import Results.EHermitianHarmonic
import Results.EExpoComplex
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
open Sobolev.Dirichlet OpenPath

def entryH (f : Plane → ℝ) (q : Plane) (i j : Fin 2) :=
  fderiv ℝ (fderiv ℝ f) q (basis2 i) (basis2 j)

theorem log_entry {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) {f : Plane → ℝ}
    (hf : ContDiffAt ℝ 2 f (tau w)) (u v : Idx) :
    fderiv ℝ (fderiv ℝ (f ∘ tau)) w (axis u) (axis v) =
    curvature w u v * fderiv ℝ f (tau w) (basis2 v.1) +
      coeff w u * (coeff w v * entryH f (tau w) u.1 v.1) := by
  rw [hessian_pullback ((tau_smooth hw).of_le (by simp)) hf,
    tau_hess hw,tau_deriv hw,tau_deriv hw,map_smul,map_smul]
  simp [entryH,mul_left_comm]

theorem log_diagonal {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) {f : Plane → ℝ}
    (hf : ContDiffAt ℝ 2 f (tau w)) (i : Fin 2) :
    (1/4:ℝ) * (fderiv ℝ (fderiv ℝ (f ∘ tau)) w (axis (i,0)) (axis (i,0)) +
      fderiv ℝ (fderiv ℝ (f ∘ tau)) w (axis (i,1)) (axis (i,1))) =
      entryH f (tau w) i i / radiusSq i w := by
  rw [log_entry hw hf,log_entry hw hf]
  obtain ⟨ha,hb⟩ := tau_harmonic hw i
  dsimp only
  rw [eq_neg_of_add_eq_zero_left ha]
  linear_combination entryH f (tau w) i i / 4 * hb

theorem log_mixed {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) {f : Plane → ℝ}
    (hf : ContDiffAt ℝ 2 f (tau w)) (i j : Fin 2) :
    fderiv ℝ (fderiv ℝ (f ∘ tau)) w (axis (0,i)) (axis (1,j)) =
      coeff w (0,i) * (coeff w (1,j) * entryH f (tau w) 0 1) := by
  rw [log_entry hw hf]
  simp [curvature]

theorem log_det {w : Z} (hw : ∀ i, 0 < ‖w i‖^2) {f : Plane → ℝ}
    (hf : ContDiffAt ℝ 2 f (tau w)) :
    let H := complexHess (f ∘ tau) w
    H.a = entryH f (tau w) 0 0 / radiusSq 0 w ∧
    determinant H = (entryH f (tau w) 0 0 * entryH f (tau w) 1 1 -
      entryH f (tau w) 0 1 ^ 2) / (radiusSq 0 w * radiusSq 1 w) := by
  intro H
  have ha : H.a = _ := log_diagonal hw hf 0
  have hd : H.d = _ := log_diagonal hw hf 1
  have he : H.c ^ 2 + H.e ^ 2 =
      ((coeff w (0,0)^2 + coeff w (0,1)^2) *
       (coeff w (1,0)^2 + coeff w (1,1)^2)) * entryH f (tau w) 0 1 ^ 2 / 16 := by
    simp only [H,complexHess,levi,log_mixed hw hf]
    ring
  refine ⟨ha,?_⟩
  rw [determinant,ha,hd,sub_sub,he,(tau_harmonic hw 0).2,(tau_harmonic hw 1).2]
  ring

#print axioms log_det
end Expo
end PolarVolumes.LocalLift

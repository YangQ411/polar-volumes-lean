import Results.EHermitianChart
import Results.TracePrimal
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath

theorem hess_form {K : Set Plane} {f : Plane → ℝ} {p : Plane → Plane}
    (P : Primal K f p) (hf : ContDiff ℝ ∞ f) (x a : Plane) :
    Gap.Q f x a = dot (fderiv ℝ p x a) a := by
  change a ⬝ᵥ (Gap.hm f x *ᵥ a) = _
  rw [Gap.Trace.primal_matrix P hf,LinearMap.toMatrix'_mulVec]
  simp [dot,dotProduct,Fin.sum_univ_two,mul_comm]

def model (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (f : Plane → ℝ) (ζ : Z) :=
  f (translate T (tau ζ)) - dot (translate T (tau ζ)) q₀

theorem diagonal_chart (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) {K : Set Plane}
    {f : Plane → ℝ} {p : Plane → Plane} {w : Z} (hw : ∀ i, 0 < ‖w i‖^2)
    (hf : ContDiff ℝ ∞ f) (P : Primal K f p) :
    let x := translate T (tau w)
    let H := complexHess (model T q₀ f) w
    H.a = Gap.Q f x (translate T (basis2 0)) / radiusSq 0 w ∧
    H.d = Gap.Q f x (translate T (basis2 1)) / radiusSq 1 w := by
  intro x H
  have hc : ContDiffAt ℝ 2 (composePot T f q₀) (tau w) := by
    have h₀ : ContDiff ℝ 2 (fun z => dot z q₀) := by unfold dot; fun_prop
    exact (((hf.of_le (m:=2) (by simp)).comp (translate T).contDiff).sub
      (h₀.comp (translate T).contDiff)).contDiffAt
  have hg' : DifferentiableAt ℝ (composeGrad T p q₀) (tau w) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp (tau w)
      (((P.jac _).comp (tau w) (translate T).differentiableAt).sub_const q₀)
  have he : fderiv ℝ (composePot T f q₀) = cotL ∘ composeGrad T p q₀ :=
    funext fun z => (compose_gradient T q₀ P.grad z).fderiv
  have hh (i : Fin 2) :
      entryH (composePot T f q₀) (tau w) i i = Gap.Q f x (translate T (basis2 i)) := by
    rw [hess_form P hf,entryH,he,(cotL.hasFDerivAt.comp _ hg'.hasFDerivAt).fderiv]
    change dot (fderiv ℝ (composeGrad T p q₀) (tau w) (basis2 i)) (basis2 i) = _
    rw [(grad_matrix T q₀ P.jac (tau w)).2,← pair_translate]
  rw [← hh,← hh]
  exact ⟨log_diagonal hw hc 0,log_diagonal hw hc 1⟩

#print axioms diagonal_chart
end Expo
end PolarVolumes.LocalLift

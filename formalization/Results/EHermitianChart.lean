import Results.EHermitianAffine
import Results.EHermitianLevi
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
open Transverse.Label OpenPath

theorem grad_matrix (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)
    {p : Plane → Plane} (hd : Differentiable ℝ p) (y : Plane) :
    let D := fderiv ℝ (composeGrad T p q₀) y
    D.det = (linearPart T).det ^ 2 * jacobian p (translate T y) ∧
    ∀ a, D a = T (fderiv ℝ p (translate T y) (translate T a)) := by
  intro D
  let R := T.toContinuousLinearEquiv.toContinuousLinearMap
  have h := R.hasFDerivAt.comp y
    (((hd _).hasFDerivAt.comp y (translate T).hasFDerivAt).sub_const q₀)
  have he : D = R.comp ((fderiv ℝ p (translate T y)).comp (translate T)) := h.fderiv
  rw [he]
  refine ⟨?_,fun _ => rfl⟩
  change LinearMap.det (T.toLinearMap.comp ((fderiv ℝ p (translate T y)).toLinearMap.comp
    (translate T).toLinearMap)) = _
  rw [LinearMap.det_comp,LinearMap.det_comp,← LinearMap.det_toMatrix' T.toLinearMap]
  change (linearPart T).det * (jacobian p (translate T y) * (translate T).det) = _
  rw [translate_det]
  ring

theorem det_entry {f : Plane → ℝ} {p : Plane → Plane} (hg : ∀ x, HasFDerivAt f (cot (p x)) x)
    {y : Plane} (hd : DifferentiableAt ℝ p y) :
    entryH f y 0 0 * entryH f y 1 1 - entryH f y 0 1 ^ 2 = (fderiv ℝ p y).det ∧
    entryH f y 0 0 = dot (fderiv ℝ p y (basis2 0)) (basis2 0) := by
  have he : fderiv ℝ f = cotL ∘ p := funext fun x => (hg x).fderiv
  have hh (a b) : entryH f y a b = dot (fderiv ℝ p y (basis2 a)) (basis2 b) := by
    rw [entryH,he,(cotL.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]; rfl
  have hs : dot (fderiv ℝ p y (basis2 0)) (basis2 1) = dot (fderiv ℝ p y (basis2 1)) (basis2 0) :=
    second_derivative_symmetric_of_eventually_of_real (f:=f)
      (Eventually.of_forall (fun x => show HasFDerivAt f ((cotL ∘ p) x) x from hg x))
      (cotL.hasFDerivAt.comp y hd.hasFDerivAt) (basis2 0) (basis2 1)
  refine ⟨?_,hh 0 0⟩
  rw [hh,hh,hh,pow_two,det_two]
  simp [basis2,dot] at hs ⊢
  rw [hs]; exact Or.inl rfl

theorem chart_determinant (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)
    {f : Plane → ℝ} {p : Plane → Plane} {w : Z} (hw : ∀ i, 0 < ‖w i‖^2)
    (hf : ContDiffAt ℝ 2 f ((linearPart T)ᵀ *ᵥ tau w))
    (hg : ∀ x, HasFDerivAt f (cot (p x)) x) (hd : Differentiable ℝ p) :
    let x := (linearPart T)ᵀ *ᵥ tau w
    let H := complexHess (fun z => let y := (linearPart T)ᵀ *ᵥ tau z; f y - dot y q₀) w
    determinant H = (linearPart T).det ^ 2 * jacobian p x / (radiusSq 0 w * radiusSq 1 w) ∧
    ((∀ d, d ≠ 0 → 0 < dot (fderiv ℝ p x d) d) → 0 < H.a) := by
  intro x H
  have hc : ContDiffAt ℝ 2 (composePot T f q₀) (tau w) := by
    have h₀ : ContDiff ℝ 2 (fun z => dot z q₀) := by unfold dot; fun_prop
    exact (hf.comp (tau w) (translate T).contDiff.contDiffAt).sub
      (h₀.comp (translate T).contDiff).contDiffAt
  have hg' : DifferentiableAt ℝ (composeGrad T p q₀) (tau w) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp (tau w)
      (((hd _).comp (tau w) (translate T).differentiableAt).sub_const q₀)
  obtain ⟨ha,he⟩ := log_det hw hc
  obtain ⟨hh,h₀⟩ := det_entry (compose_gradient T q₀ hg) hg'
  obtain ⟨hm,hv⟩ := grad_matrix T q₀ hd (tau w)
  rw [hh,hm] at he
  refine ⟨he,fun hp => ?_⟩
  rw [h₀,hv,← pair_translate] at ha
  exact (div_pos (hp _ (translate_pos T)) (hw 0)).trans_eq ha.symm

#print axioms chart_determinant
end Expo
end PolarVolumes.LocalLift

import Results.FLimitPullback
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


theorem second_ricci_difference {K : Set Plane}
    {f f₀ : Plane → ℝ} {p p' : Plane → Plane} {t c : ℝ}
    (P : Primal K f p) (B : Primal K f₀ p') (hf : Equation f f₀ p p' t c)
    (ht : t < 1) (x : Plane) :
    (-ricci f p x - c)/(3*(1-t)) = f x - f₀ x := by
  have h : 3*(1-t) ≠ 0 := ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr ht))
  apply (div_eq_iff h).mpr
  have H := hf x
  rw [Real.log_div (P.det_pos _).ne' (B.det_pos _).ne',
    Real.log_div (by positivity) (B.det_pos _).ne',
    Real.log_mul (show (9:ℝ) ≠ 0 by norm_num) (Real.exp_pos _).ne',
    Real.log_exp] at H
  rw [ricci,Real.log_div (by positivity) (P.det_pos _).ne',
    Real.log_mul (show (9:ℝ) ≠ 0 by norm_num) (Real.exp_pos _).ne',
    Real.log_exp]
  linarith

include H in
/-- On Path II below one the current primal potential minus the entropy reference
has a smooth representative in the fixed entropy chart. The inverse
Jacobian needed for the boundary change follows from the equation. -/
theorem second_fixed_rep (hr : EntropyReference height hv T.target φ₀ p₀)
    {f : Plane → ℝ} {p : Plane → Plane} {t c : ℝ}
    (P : Primal (body v z) f p) (hf : Equation f φ₀ p p₀ t c) (ht : t < 1)
    {D : ℝ} (hbound : ∀ x, jacobian p x / jacobian p₀ x ≤ Real.exp (2*D))
    (hrec : Reconstructed height hv T.target f p) :
    ∃ w : Plane → ℝ, ContDiff ℝ ∞ w ∧ ∀ x, w (p₀ x) = f x - φ₀ x := by
  obtain ⟨dh₀,dk₀,hd₀,b,hφ,hp⟩ := hr
  obtain ⟨h,k,dh,dk,hd,hf',hp'⟩ := hrec
  let B := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh₀ dk₀ hd₀ height T.target.compact
  let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
  have hB : B.g = Reference.g v F z := by
    change Weight.grad v F z (fun _ => 0) = Reference.g v F z
    funext q
    simp [Weight.grad]
  obtain ⟨Y,hY,eY⟩ := entropy_transport hv H B U hB hd₀ k dk rfl
  let m := (Real.exp (2*D))⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hrev (x) : m ≤ jacobian B.q x / jacobian U.q x := by
    have e₁ : jacobian p₀ x = jacobian B.q x := congrArg (fun q => jacobian q x) hp
    have e₂ : jacobian U.q x = jacobian p x := congrArg (fun q => jacobian q x) hp'
    rw [← e₁,e₂]
    have h := one_div_le_one_div_of_le (div_pos (P.det_pos x) (T.reference.det_pos x)) (hbound x)
    simpa only [one_div,inv_div] using h
  obtain ⟨Z,hZ,eZ⟩ := inverse_transport_global H (U:=U) (V:=B) T.target hY eY m hm hrev
  obtain ⟨r,hr,er⟩ := ambient_ricci height hv H h k dh dk hd T.target.compact 0
  have e (x) : r (Z (p₀ x)) = ricci f p x := by
    rw [congrFun hp x,show Z (B.q x) = U.q x from eZ x]
    have e' := er x
    simp only [sub_zero] at e'
    exact e'.trans (congrArg₂ (fun f p => ricci f p x) hf' hp')
  refine ⟨fun q => (-r (Z q) - c)/(3*(1-t)),?_,fun x => ?_⟩
  · exact ((hr.comp hZ).neg.sub contDiff_const).div_const _
  · dsimp only
    rw [e]
    exact second_ricci_difference P T.reference hf ht x

#print axioms second_fixed_rep
end PolarVolumes.LocalLift

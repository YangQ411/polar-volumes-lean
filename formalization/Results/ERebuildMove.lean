import Results.EFluxRatio
import Results.EGeoRefBeta
import Results.EBanachDescent
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

open Transverse.Label

theorem baseGrad_smooth {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (baseGrad u) := by
  apply contDiff_pi.mpr
  intro i
  exact (hu.fderiv_right (m:=∞) (by simp)).clm_apply
    (show ContDiff ℝ ∞ (fun _ : Plane => (Pi.single i 1 : Plane)) from contDiff_const)

include hv dk hd in
theorem smooth_move {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) :
    let Y := move (baseFlux (invM v F z k) u)
    (∀ q ∈ body v z, ContDiffAt ℝ ∞ Y q) ∧
    ∃ R : ι → Plane → ℝ, ∀ i y, y ∈ body v z → ContDiffAt ℝ ∞ (R i) y ∧
      ℓ v z (Y y) i = ℓ v z y i * R i y := by
  intro Y
  have hg := baseGrad_smooth hu
  constructor
  · intro q hq
    have hi := (inv_smooth v F z k (dk q hq) (hd q hq)).2
    exact contDiffAt_id.add (FluxJet.smooth_action (invM v F z k) (q:=id)
      hi contDiffAt_id hg.contDiffAt)
  · choose R hr using FluxJet.label_factor hv k dk hd (baseGrad u)
      (fun x _ => hg.contDiffAt)
    exact ⟨R,hr⟩

include T H ha in
theorem smooth_jacobian (u : A.TwoSpace α) (w : Plane → ℝ)
    (hw : EqOn w (jetValue u) (body v z))
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hq : GeometricPolynomial v F z k L Q)
    (hp : ∀ q ∈ body v z, 0 < 1 + descend (L u + Q u u) q)
    (hy : ∀ q ∈ body v z, ContDiffAt ℝ ∞ (move (baseFlux (invM v F z k) w)) q) :
    let Y := move (baseFlux (invM v F z k) w)
    EqOn Y (move (displacement v F z k u)) (interior (body v z)) ∧
    ∀ q ∈ body v z, 0 < jacobian Y q := by
  intro Y
  have hg : EqOn Y (move (displacement v F z k u)) (interior (body v z)) := by
    intro q hq
    have he : w =ᶠ[𝓝 q] jetValue u := (isOpen_interior.eventually_mem hq).mono fun x hx => hw (interior_subset hx)
    unfold Y move displacement baseFlux baseGrad
    rw [he.fderiv_eq]
  refine ⟨hg,?_⟩
  have hi : EqOn (jacobian Y) (fun q => 1 + descend (L u + Q u u) q)
      (interior (body v z)) := by
    intro q h
    have he : Y =ᶠ[𝓝 q] move (displacement v F z k u) :=
      (isOpen_interior.eventually_mem h).mono fun _ he => hg he
    have hj := (hy q (interior_subset h)).differentiableAt (by simp)
    have hd' := hj.congr_of_eventuallyEq he.symm
    have hf : DifferentiableAt ℝ (displacement v F z k u) q := by
      have hh := hd'.sub (differentiableAt_id (𝕜:=ℝ) (x:=q))
      simpa only [Pi.sub_def,move,id_eq,add_sub_cancel_left] using hh
    have hx := move_jacobian id _ q (differentiableAt_id) hf
    change jacobian (move (displacement v F z k u)) q = _ at hx
    dsimp only
    rw [jacobian,he.fderiv_eq,← jacobian,hx,descend_add,(hq u q h).1,(hq u q h).2]
    rw [show jacobian id q = 1 by rw [jacobian,fderiv_id]; exact LinearMap.det_id,mul_one,← add_assoc]
    rfl
  have hall := hi.of_subset_closure
    (fun x hx => (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hy x hx).fderiv_right (m:=0) (by simp)).continuousAt).continuousWithinAt)
    (continuousOn_const.add (H.descent ha _)) interior_subset (by
      rw [T.target.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.target.inside⟩]
      exact subset_closure)
  intro q hq
  rw [hall hq]
  exact hp q hq

#print axioms smooth_move
#print axioms smooth_jacobian
end PolarVolumes.LocalLift

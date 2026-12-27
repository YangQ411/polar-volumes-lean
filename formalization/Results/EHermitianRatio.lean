import Results.EHermitianChart
import Results.EHermitianVariation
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
open OpenPath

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

variable {s : Set Plane}

include hv dk hd H ha in
theorem varied_block (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (a : LiftDomain v z s) (w : Z) (hD : y w ∈ a.D)
    (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) (u : A.TwoSpace α)
    (b : ℝ) :
    let ζ := coord (R a F k) w
    let f := fun x => U.ψ x - b
    let f' := fun x => f x + jetValue u (U.q x)
    let fixed := fun t : Z => (linearPart a.T)ᵀ *ᵥ tau t
    plus (complexHess (fun t => f (fixed t) - dot (fixed t) a.q₀) ζ)
      (actual (coord (R a F k)) (jetValue u ∘ liftPoint a.T a.q₀) w) =
      complexHess (fun t => f' (fixed t) - dot (fixed t) a.q₀) ζ := by
  intro ζ f f' fixed
  have hc : ContDiffAt ℝ 2 fixed ζ :=
    (translate a.T).contDiff.contDiffAt.comp ζ ((tau_smooth (dual_relation hv a k w hw).2).of_le (by simp))
  have hf : ContDiff ℝ ∞ f := TraceRef.smooth_primal U (U.primal.shift b)
  have hd' : ContDiff ℝ 2 (fun x => dot x a.q₀) := by unfold dot; fun_prop
  have hu : ContDiffAt ℝ 2 (fun t => jetValue u (U.q (fixed t))) ζ :=
    (H.interior_c2 hv u ha (U.mem _)).comp ζ
      (((TraceRef.smooth_inverse U).contDiffAt.of_le (by simp)).comp ζ hc)
  have hf' : ContDiffAt ℝ 2 (fun t => f (fixed t) - dot (fixed t) a.q₀) ζ :=
    (((hf.contDiffAt.of_le (by simp))).comp ζ hc).sub (hd'.contDiffAt.comp ζ hc)
  rw [variation hv k dk hd H ha U hU a w hD hw u,← complex_add hf' hu]
  congr 1
  funext t
  unfold f'
  ring

include height hv dh dk hd H ha in
theorem interior_ratio (hk : IsCompact (body v z)) (b : ℝ)
    (a : LiftDomain v z s) (w : Z) (hD : y w ∈ a.D)
    (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) (u : A.TwoSpace α)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hq : GeometricPolynomial v F z k L Q) :
    let G := basic a F h k b w
    let D := actual (coord (R a F k)) (jetValue u ∘ liftPoint a.T a.q₀) w
    determinant (plus G D) =
      (1 + descend (L u + Q u u) (liftPoint a.T a.q₀ w)) * determinant G := by
  intro G D
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  let q := liftPoint a.T a.q₀ w
  let ζ := coord (R a F k) w
  let x := (linearPart a.T)ᵀ *ᵥ tau ζ
  let f := fun x => U.ψ x - b
  let f' := fun x => f x + jetValue u (U.q x)
  let p := move (displacement v F z k u) ∘ U.q
  have hp : Differentiable ℝ p := fun t =>
    (differentiableAt_id.add (jet_flux_diff hv dk hd H ha u (U.mem t))).comp t
      (U.differentiable_q t)
  have hpos := (dual_relation hv a k w hw).2
  have hf : ContDiffAt ℝ 2 f x :=
    (TraceRef.smooth_primal U (U.primal.shift b)).contDiffAt.of_le (by simp)
  have hf' : ContDiffAt ℝ 2 f' x := hf.add ((H.interior_c2 hv u ha (U.mem x)).comp x
    ((TraceRef.smooth_inverse U).contDiffAt.of_le (by simp)))
  have hbase := (chart_determinant a.T a.q₀ hpos hf (U.primal.shift b).grad U.differentiable_q).1
  have hnew := (chart_determinant a.T a.q₀ hpos hf' (flux_gradient hv k dk hd U rfl b u H ha) hp).1
  have he : U.q x = q := by
    have hx : U.g q = x := (dual_relation hv a k w hw).1
    rw [← hx,U.left _ hw]
  have hj : jacobian p x = (1 + descend (L u + Q u u) q) * jacobian U.q x := by
    rw [descend_add,(hq u q hw).1,(hq u q hw).2,← add_assoc,← he]
    exact move_jacobian U.q _ x (U.differentiable_q x) (jet_flux_diff hv dk hd H ha u (U.mem x))
  unfold G D
  rw [basic_interior hv h k dh dk hd height hk b a w hD hw]
  have hplus := varied_block hv k dk hd H ha U rfl a w hD hw u b
  dsimp only at hbase hnew hplus
  rw [hplus,hnew,hbase]
  change (linearPart a.T).det ^ 2 * jacobian p x / (radiusSq 0 ζ * radiusSq 1 ζ) =
    (1 + descend (L u + Q u u) q) * ((linearPart a.T).det ^ 2 * jacobian U.q x / (radiusSq 0 ζ * radiusSq 1 ζ))
  rw [hj]
  ring

#print axioms interior_ratio
end Expo
end PolarVolumes.LocalLift

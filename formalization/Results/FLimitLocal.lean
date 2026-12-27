import Results.FLimitFrame
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace Expo
open Transverse.Label OpenPath
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)


theorem limit_local_ratio (a : LiftDomain v z s) (x : Z)
    (hi : liftPoint a.T a.q₀ x ∈ interior (body v z)) (g : Z → Z)
    (hg : InverseJet (coordinate a F) x g)
    (u w : Plane → ℝ) (hu : ContDiff ℝ ∞ u) (heu : EqOn u w (body v z))
    (t c : ℝ)
    (he : determinant (complexHess ((refPot a F b + pull a w) ∘ g) (coordinate a F x)) =
      determinant (complexHess (refPot a F b ∘ g) (coordinate a F x)) *
        Real.exp (t * refRicci a F b x + c)) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    let X := translate a.T (tau (coordinate a F x))
    jacobian (baseGrad (fun y => φ₀ y + w (U.q y))) X / jacobian U.q X =
        Real.exp (t * ricci φ₀ U.q X + c) := by
  intro U φ₀ X
  let ζ := coordinate a F x
  let Y := move (baseFlux (invM v F z (fun _ => 0)) u)
  let f := fun y => φ₀ y + u (U.q y)
  let p := Y ∘ U.q
  have hgr : ∀ y, HasFDerivAt f (cot (p y)) y :=
    moved_gradient hv (fun _ => 0) dk hd U rfl b hu
  have he' : (fun y => φ₀ y + w (U.q y)) = f := by
    funext y
    unfold f
    rw [heu (interior_subset (U.mem y))]
  rw [he',baseGrad_of_cot hgr]
  obtain ⟨hY,_⟩ := smooth_move hv (fun _ => 0) dk hd hu
  have hp : Differentiable ℝ p := fun y =>
    ((hY _ (interior_subset (U.mem y))).differentiableAt (by simp)).comp y (U.differentiable_q y)
  have hf₀ : ContDiff ℝ ∞ φ₀ := TraceRef.smooth_primal U (U.primal.shift b)
  have hf : ContDiff ℝ ∞ f := hf₀.add (hu.comp (TraceRef.smooth_inverse U))
  have hw : ∀ i, 0 < ‖ζ i‖^2 := (dual_relation hv a 0 x hi).2
  have ha : determinant (complexHess (model a.T a.q₀ f) ζ) =
      (linearPart a.T).det ^ 2 * jacobian p X / (radiusSq 0 ζ * radiusSq 1 ζ) :=
    (chart_determinant a.T a.q₀ hw (hf.contDiffAt.of_le (by simp)) hgr hp).1
  have hb : determinant (complexHess (model a.T a.q₀ φ₀) ζ) =
      (linearPart a.T).det ^ 2 * jacobian U.q X / (radiusSq 0 ζ * radiusSq 1 ζ) :=
    (chart_determinant a.T a.q₀ hw (hf₀.contDiffAt.of_le (by simp))
      (U.primal.shift b).grad U.differentiable_q).1
  obtain ⟨he₁,he₂⟩ := limit_frame height hv dh dk hd hk b a x hi g hg u w heu
  have hr : refRicci a F b x = ricci φ₀ U.q X :=
    (refRicci_relation height hv dh dk hd hk b a x hi).2.1
  rw [he₁,he₂,hr] at he
  change determinant (complexHess (model a.T a.q₀ f) ζ) =
    determinant (complexHess (model a.T a.q₀ φ₀) ζ) * _ at he
  rw [ha,hb] at he
  have hz : 0 < radiusSq 0 ζ * radiusSq 1 ζ := mul_pos (hw 0) (hw 1)
  have hd' : (linearPart a.T).det ≠ 0 := (linearPart_unit a.T).ne_zero
  rw [div_mul_eq_mul_div,div_left_inj' hz.ne',mul_assoc] at he
  rw [div_eq_iff (U.primal.det_pos X).ne',mul_comm]
  exact mul_left_cancel₀ (pow_ne_zero 2 hd') he

#print axioms limit_local_ratio
end Expo
end PolarVolumes.LocalLift

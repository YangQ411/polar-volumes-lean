import Results.FLimitLocal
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


/-- Descend the determinant equation of the limit on the exponential cover.
No quantitative bounds or positivity for the new primal function are assumed. -/
theorem second_lift_determinant (H : Genuine v z A)
    (w : Plane → ℝ) (hs : ∀ i, ContDiffOn ℝ ∞ (w ∘ A.proj i) (A.U i)) (t c : ℝ)
    (he : ∀ i {s : Set Plane} (a : LiftDomain v z s), IsOpen s →
      A.U i = domain a.T a.q₀ s → A.proj i = liftPoint a.T a.q₀ →
      ∀ x ∈ A.U i, ∃ g, InverseJet (coordinate a F) x g ∧
        determinant (complexHess ((refPot a F b + pull a w) ∘ g) (coordinate a F x)) =
        determinant (complexHess (refPot a F b ∘ g) (coordinate a F x)) *
          Real.exp (refRicci a F b x - 3*t*pull a w x + c)) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    ∀ x, jacobian (baseGrad (fun y => φ₀ y + w (U.q y))) x / jacobian U.q x =
        Real.exp (ricci φ₀ U.q x - 3*t*w (U.q x) + c) := by
  intro U φ₀ x
  obtain ⟨u,hu,heu⟩ := H.smooth_extension hs
  have hq : U.q x ∈ range A.point := by rw [H.2]; exact interior_subset (U.mem x)
  obtain ⟨y,hy⟩ := hq
  obtain ⟨s,ho,a,hU,hp⟩ := H.1 y.i
  obtain ⟨g,hg,he'⟩ := he y.i a ho hU hp y.x y.hx
  rw [Cover.point,hp] at hy
  have hi : liftPoint a.T a.q₀ y.x ∈ interior (body v z) := by rw [hy]; exact U.mem x
  have hx : translate a.T (tau (coordinate a F y.x)) = x :=
    U.primal.injective ((refRicci_relation height hv dh dk hd hk b a y.x hi).1.trans hy)
  have hr := limit_local_ratio height hv dh dk hd hk b a y.x hi g hg u w hu heu 1
    (-(3*t*pull a w y.x) + c) (by rw [one_mul,← add_assoc,← sub_eq_add_neg]; exact he')
  dsimp only at hr
  rw [hx,one_mul,← add_assoc,← sub_eq_add_neg] at hr
  have heq : pull a w y.x = w (U.q x) := congrArg w hy
  rwa [heq] at hr

#print axioms second_lift_determinant
end Expo
end PolarVolumes.LocalLift

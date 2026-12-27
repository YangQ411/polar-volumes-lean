import Results.FMetricCompare
import Results.EExpoPositive
import Results.FMetricReal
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)

def coordinate (a : LiftDomain v z s) (F : Fan ι) : Z → Z := coord (R a F 0)

def refPot (a : LiftDomain v z s) (F : Fan ι) (b : ℝ) : Z → ℝ := base a F 0 0 b

def pull (a : LiftDomain v z s) (w : Plane → ℝ) : Z → ℝ := w ∘ liftPoint a.T a.q₀

def refRicci (a : LiftDomain v z s) (F : Fan ι) (b : ℝ) : Z → ℝ :=
  pull a (FluxJet.cleared v F z 0 0 b)

def chartBlock (a : LiftDomain v z s) (F : Fan ι) (b : ℝ) (w : Plane → ℝ) :=
  actual (coordinate a F) (refPot a F b + pull a w)

theorem control_closure (a : LiftDomain v z s) (hs : IsOpen s)
    (U : Barrier (body v z)) (f g : Z → ℝ)
    (hf : ContinuousOn f (closure (domain a.T a.q₀ s)))
    (hg : ContinuousOn g (closure (domain a.T a.q₀ s)))
    (he : ∀ w ∈ domain a.T a.q₀ s, liftPoint a.T a.q₀ w ∈ interior (body v z) → f w ≤ g w) :
    ∀ w ∈ closure (domain a.T a.q₀ s), f w ≤ g w := by
  intro w hw
  have e : |g w - f w| = g w - f w :=
    from_interior a hs U (fun y => |g y - f y|) (fun y => g y - f y)
      (hg.sub hf).abs (hg.sub hf) (fun y hy h => abs_of_nonneg (sub_nonneg.mpr (he y hy h))) hw
  exact sub_nonneg.mp (abs_eq_self.mp e)

theorem pull_smooth (a : LiftDomain v z s) {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (pull a w) := hw.comp (lift_smooth _ _)

include dh dk hd in
theorem refRicci_smooth (a : LiftDomain v z s) {x : Z} (hx : y x ∈ a.D) :
    ContDiffAt ℝ ∞ (refRicci a F b) x := by
  apply FluxJet.cleared_smooth _ _ dh dk hd b _ (lift_smooth _ _)
  filter_upwards [y_smooth.continuous.continuousAt.eventually
    (a.patch.domain.mem_nhds hx)] with w hw
  exact a.patch.mem ⟨hw,y_quadrant w⟩

theorem SmoothBlock.trace {B : Z → OpenPath.Block ℝ} {x : Z} (h : SmoothBlock B x) :
    ContDiffAt ℝ ∞ (fun y => blockTrace (B y)) x := h.1.add h.2.1

#print axioms control_closure
#print axioms refRicci_smooth
end Expo
end PolarVolumes.LocalLift

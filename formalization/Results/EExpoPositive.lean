import Results.EExpoBridge
import Results.EExpoClear
import Results.EExpoClosed
import Results.EHermitianChart
import Results.TracePrimal
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath
variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (height : ∀ i, (v i).2.2 = 1) (hk : IsCompact (body v z)) (b : ℝ)

include hv dh dk hd height hk in
theorem basic_closed (a : LiftDomain v z s) (hs : IsOpen s) :
    ∀ w ∈ closure (domain a.T a.q₀ s),
      determinant (basic a F h k b w) = density a F k w ∧ Good (basic a F h k b w) := by
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  refine closed_good a hs U (basic a F h k b) (density a F k)
    (fun w hw => basic_smooth hv h k dh dk hd b a w (a.valid hw) U rfl)
    (fun w hw => (density_smooth hv a dk hd w (a.valid hw)).continuousAt.continuousWithinAt)
    (fun w hw => density_pos a hd w (a.valid hw)) ?_
  intro w hw hi
  have hD := a.valid (subset_closure hw)
  obtain ⟨hg,hz⟩ := dual_relation hv a k w hi
  change U.g (liftPoint a.T a.q₀ w) = _ at hg
  have hm := U.primal.shift b
  have hx := chart_determinant a.T a.q₀ hz ((TraceRef.smooth_primal U hm).of_le
    (m:=2) (by simp)).contDiffAt hm.grad hm.jac
  rw [basic_interior hv h k dh dk hd height hk b a w hD hi]
  refine ⟨hx.1.trans ?_,hx.2 (hm.positive _)⟩
  rw [← hg]
  exact cancel_radii hv a dk hd U rfl w hi

#print axioms basic_closed
end Expo
end PolarVolumes.LocalLift

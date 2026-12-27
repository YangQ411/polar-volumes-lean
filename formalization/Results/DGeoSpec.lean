import Results.CAtlasUpgrade
import Results.OpenOperator
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 17000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

/-- The complete radial divergence is required in every genuine presentation
of every chart. In particular the formula holds at the zero axes. -/
def GeometricOperator (v : ι → Vec) (F : Fan ι) (z : Plane) (k : Plane → Plane)
    (α : ℝ) (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α) : Prop :=
  ∀ (u : A.TwoSpace α) i {s : Set Plane} (a : LiftDomain v z s), IsOpen s →
    A.U i = domain a.T a.q₀ s → A.proj i = liftPoint a.T a.q₀ →
    ∀ w ∈ A.U i, descend (L u) (A.proj i w) =
      divergence (inverseBlock (remainder v F z a.T a.q₀ a.i a.j k))
        (jetValue u ∘ A.proj i) w

#print axioms GeometricOperator
end PolarVolumes.LocalLift

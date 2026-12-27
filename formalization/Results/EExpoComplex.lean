import Results.EExpoScale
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

def complexHess (u : Z → ℝ) (z : Z) : OpenPath.Block ℝ :=
  levi (axis (0,0)) (axis (0,1)) (axis (1,0)) (axis (1,1)) (fderiv ℝ (fderiv ℝ u) z)

#print axioms complexHess
end Expo
end PolarVolumes.LocalLift

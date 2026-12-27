import Results.PlusQField
import Results.PlusAtlas
import Results.PlusReal
noncomputable section
namespace PolarVolumes.Plus
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord)
open scoped ContDiff Topology Real Matrix Classical Manifold IntermediateField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000

namespace Quadratic
def Identified (w : Plane) : Prop :=
  direction w = ![-4+Real.sqrt 13,0,3] ∧ 2*fan.polarArea w/27 = (46+13*Real.sqrt 13)/324

theorem metricExistence :
    AffineRealization ray apex ∧ ∃ w, Identified w ∧
      Witness fan ray nextIndex splitting covered w 2 2 := by
  have af := toricCone.2.2.2.2
  obtain ⟨w,hz,hm,hb,hv,hr,hi,hd,_⟩ := minimumDegree
  refine ⟨af,w,⟨hb,hv⟩,?_⟩
  exact realize fan ray nextIndex splitting covered _ height_one dual_eq all_faces
    af.1.1 patch0 latticeCone smoothCone equivariant labels_eq smooth_bridge
    ⟨hz,hm⟩ hr hi hd

def chosenCenter : Plane := metricExistence.2.choose

theorem realized : Identified chosenCenter ∧
    Witness fan ray nextIndex splitting covered chosenCenter 2 2 :=
  metricExistence.2.choose_spec

def solution := realized.2.2.2.choose
def chartData := realized.2.2.2.choose_spec.choose
theorem positive : ReebSlice.positive ray (direction chosenCenter) :=
  realized.2.2.2.choose_spec.choose_spec.choose

theorem minimizingReeb :
    Identified chosenCenter ∧ PolarMinimum fan chosenCenter ∧
    ReebSlice.slice ray = direction '' interior fan.body ∧
    SasakiEinstein chartData covered positive splitting nextIndex ∧
    GeometricMinimum chartData covered positive := by
  obtain ⟨he,hg,_⟩ := realized.2.2.2.choose_spec.choose_spec.choose_spec
  exact ⟨realized.1,realized.2.2.1,ReebSlice.slice_eq fan ray dual_eq,he,hg⟩

theorem sphereRatio :
    SasakiEinstein chartData covered positive splitting nextIndex ∧
    GeometricMinimum chartData covered positive ∧
    ∃! ν, ExactVolume chartData covered positive fan 2 ν := by
  obtain ⟨he,hg,_,hu⟩ := realized.2.2.2.choose_spec.choose_spec.choose_spec
  exact ⟨he,hg,hu⟩

theorem closureRank :
    SasakiEinstein chartData covered positive splitting nextIndex ∧
    GeometricMinimum chartData covered positive ∧
    ActualRank chartData covered positive 2 ∧
    (∃! ν, ExactVolume chartData covered positive fan 2 ν) ∧ Occurs 4 2 2 := by
  obtain ⟨he,hg,ha,hu⟩ := realized.2.2.2.choose_spec.choose_spec.choose_spec
  exact ⟨he,hg,ha,hu,occurs _ _ _ _ _ _ realized.2⟩

#print axioms metricExistence
#print axioms minimizingReeb
#print axioms sphereRatio
#print axioms closureRank
end Quadratic
end PolarVolumes.Plus

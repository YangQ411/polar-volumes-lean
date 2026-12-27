import Results.PlusOField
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

namespace Octic
def Identified (w : Plane) : Prop :=
  ∃ x ∈ interval, elim x = 0 ∧ w = center x ∧ 2*fan.polarArea w/27 = numU x / denV x

theorem metricExistence :
    AffineRealization ray apex ∧ ∃ w, Identified w ∧
      Witness fan ray nextIndex splitting covered w 3 8 := by
  have af := toricCone.2.2.2.2
  obtain ⟨x,hx,he,hm,hv,hr,hi,hd,_⟩ := minimumDegree
  refine ⟨af,center x,⟨x,hx,he,rfl,hv⟩,?_⟩
  exact realize fan ray nextIndex splitting covered _ height_one dual_eq all_faces
    af.1.1 patch0 latticeCone smoothCone equivariant labels_eq smooth_bridge
    hm hr hi hd

def chosenCenter : Plane := metricExistence.2.choose

theorem realized : Identified chosenCenter ∧
    Witness fan ray nextIndex splitting covered chosenCenter 3 8 :=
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
    ∃! ν, ExactVolume chartData covered positive fan 8 ν := by
  obtain ⟨he,hg,_,hu⟩ := realized.2.2.2.choose_spec.choose_spec.choose_spec
  exact ⟨he,hg,hu⟩

theorem closureRank :
    SasakiEinstein chartData covered positive splitting nextIndex ∧
    GeometricMinimum chartData covered positive ∧
    ActualRank chartData covered positive 3 ∧
    (∃! ν, ExactVolume chartData covered positive fan 8 ν) ∧ Occurs 5 3 8 := by
  obtain ⟨he,hg,ha,hu⟩ := realized.2.2.2.choose_spec.choose_spec.choose_spec
  exact ⟨he,hg,ha,hu,occurs _ _ _ _ _ _ realized.2⟩

#print axioms metricExistence
#print axioms minimizingReeb
#print axioms sphereRatio
#print axioms closureRank
end Octic
end PolarVolumes.Plus

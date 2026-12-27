import Results.IRank
import Results.HGlobalWitness
import Results.FlowTransfer
import Results.Cone

noncomputable section
open MeasureTheory Set
open scoped Real
namespace PolarVolumes.PentagonToric
open Transfer Transverse Area Flow Comparison
variable {z : Plane} {L : Type} [MeasurableSpace L] [TopologicalSpace L] [T2Space L]

/-- Conditional coordinate transfer. This neither asserts nor assumes a metric existence theorem. -/
theorem comparison_of_coordinates (hz : z ∈ interior PentagonGeometry.fan.body)
    (S : Solution (interior (body ray z))) (D : VolumeData ray z S L) (E : ActionData D) :
    ReebSlice.Minimizes ray (direction z) ∧
    ComparisonResult D E PentagonGeometry.fan 3 11 univ ∧
    Nonempty (T₃ ≃ₜ ↥(closure (range E.ξ))) := by
  obtain ⟨h,hm⟩ := solution_P z hz S
  have hv := Transfer.compare D E _ GoodCone.Pentagon.dual_eq
    Analytic.Patch.Pentagon.covered Moment.equivariantP h
  obtain ⟨e⟩ := hv.2.2.2.2.2.1
  exact ⟨hm,hv,⟨(Homeomorph.Set.univ T₃).symm.trans e⟩⟩

#print axioms comparison_of_coordinates
end PolarVolumes.PentagonToric

namespace PolarVolumes.PentagonToric
open Transverse.Input Analytic Analytic.LinkIntegral Analytic.Patch Transverse Area Comparison
open scoped Matrix
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 26000
set_option synthInstance.maxHeartbeats 480000

/-- The chosen terminal datum realizes the punctured toric cone and its unit Einstein link. -/
theorem metricExistence :
    chosenP.realized ∧ PolarMinimum PentagonGeometry.fan chosenP.center ∧
    let s := chosenP.seed
    let S := s.D.primal s.hz GoodCone.Pentagon.dual_eq height_one
    ∀ x, S.q ((3:ℝ) • x) = s.p x ∧
      jacobian s.p x = 9 * Real.exp (-S.ψ ((3:ℝ) • x)) := by
  refine ⟨⟨toricCone.1,toricCone.2.2.2.2,?_⟩,polar_minimum chosenP.comparison,chosenP.seed.scaling⟩
  exact global_cone chosenP.seed.chart Pentagon.covered chosenP.seed.hp Reduction.pentagon
    chosenP.seed.sectionData toricCone.2.2.1 Moment.equivariantP nextIndex
    pentagon_labels pentagon_bridge

/-- The same metric gives the contact generator and its geometric minimum. -/
theorem minimizingReeb :
    chosenP.realized ∧ PolarMinimum PentagonGeometry.fan chosenP.center ∧
    ReebSlice.slice ray = direction '' interior PentagonGeometry.fan.body ∧
    direction chosenP.center = ![3*chosenP.center 0,3*chosenP.center 1,3] ∧
    GeometricMinimum chosenP.seed.chart Pentagon.covered chosenP.seed.hp := by
  obtain ⟨he,hm,_⟩ := metricExistence
  refine ⟨he,hm,ReebSlice.slice_eq _ _ GoodCone.Pentagon.dual_eq,
    rfl,?_⟩
  exact geometric_minimum chosenP.seed.chart Pentagon.covered chosenP.seed.hp PentagonGeometry.fan
    GoodCone.Pentagon.dual_eq chosenP.seed.sectionData chosenP.comparison
    chosenP.minimal (contact_torus _ _ _ Moment.equivariantP)

/-- The unique measure determined locally by the induced metric has this sphere ratio. -/
theorem sphereRatio :
    chosenP.realized ∧ PolarMinimum PentagonGeometry.fan chosenP.center ∧
    GeometricMinimum chosenP.seed.chart Pentagon.covered chosenP.seed.hp ∧
    ∃! ν, ExactVolume chosenP.seed.chart Pentagon.covered chosenP.seed.hp PentagonGeometry.fan 11 ν := by
  obtain ⟨he,hm,_,_,hg⟩ := minimizingReeb
  obtain ⟨μ,hμ,hu⟩ := hg.2.2.1
  have hv := exact_volume chosenP.seed.chart Pentagon.covered chosenP.seed.hp PentagonGeometry.fan
    GoodCone.Pentagon.dual_eq chosenP.seed.sectionData chosenP.comparison μ hμ
  refine ⟨he,hm,hg,μ,hv,fun ν hν => hu ν hν.1.2.1⟩

#print axioms metricExistence
#print axioms minimizingReeb
#print axioms sphereRatio
end PolarVolumes.PentagonToric

namespace PolarVolumes.PentagonToric
open Transverse.Input Analytic Analytic.LinkIntegral Analytic.Patch Transverse Area Comparison
open scoped Matrix
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 26000
set_option synthInstance.maxHeartbeats 480000

/-- Both rank interpretations on the smooth Einstein link of the certified minimizer. -/
theorem closureRank :
    chosenP.realized ∧ PolarMinimum PentagonGeometry.fan chosenP.center ∧
    CertifiedPentagon chosenP.center ∧
    direction chosenP.center = ![3*chosenP.center 0,3*chosenP.center 1,3] ∧
    GeometricMinimum chosenP.seed.chart Pentagon.covered chosenP.seed.hp ∧
    ActualRank chosenP.seed.chart Pentagon.covered chosenP.seed.hp 3 := by
  obtain ⟨he,hm,_,hb,hg⟩ := minimizingReeb
  obtain ⟨hc,hr⟩ := pentagon_identified _ hm
  exact ⟨he,hm,hc,hb,hg,actual_rank _ _ _ Moment.equivariantP height_one hg.2.1 hr⟩

/-- The degree of the measured sphere ratio violates (1.19) on this very link. -/
theorem msyVerdict :
    chosenP.realized ∧ PolarMinimum PentagonGeometry.fan chosenP.center ∧
    CertifiedPentagon chosenP.center ∧
    GeometricMinimum chosenP.seed.chart Pentagon.covered chosenP.seed.hp ∧
    ActualRank chosenP.seed.chart Pentagon.covered chosenP.seed.hp 3 ∧
    DegreeDiscrepancy chosenP.seed.chart Pentagon.covered chosenP.seed.hp PentagonGeometry.fan 3 11 4 := by
  obtain ⟨he,hm,hc,_,hg,hr⟩ := closureRank
  exact ⟨he,hm,hc,hg,hr,discrepancy _ _ _ _ sphereRatio.2.2.2 (by norm_num) (by norm_num)⟩

#print axioms closureRank
#print axioms msyVerdict
end PolarVolumes.PentagonToric

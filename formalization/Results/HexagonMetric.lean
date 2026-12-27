import Results.IRank
import Results.HGlobalWitness
import Results.FlowTransfer
import Results.Cone

noncomputable section
open MeasureTheory Set
open scoped Real
namespace PolarVolumes.HexagonToric
open Transfer Transverse Area Flow Comparison
variable {z : Plane} {L : Type} [MeasurableSpace L] [TopologicalSpace L] [T2Space L]

/-- Conditional coordinate transfer, with the historical height-first expression. -/
theorem comparison_of_coordinates (hz : z ∈ interior HexagonFan.fan.body)
    (S : Solution (interior (body ray z))) (D : VolumeData ray z S L) (E : ActionData D) :
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧ z = ![1,3*t] ∧
      direction z = ![3,9*t,3] ∧
      ![direction z 2,direction z 0,direction z 1] = ![3,3,9*t] ∧
      ReebSlice.Minimizes ray (direction z) ∧
      ComparisonResult D E HexagonFan.fan 2 3 diagonal ∧
      relativeVolume D = (20+52*t-20*t^2)/243 ∧
      Nonempty (T₂ ≃ₜ ↥(closure (range E.ξ))) := by
  obtain ⟨t,ht,he,ez,h,hm⟩ := solution_H z hz S
  have hv := Transfer.compare D E _ GoodCone.Hexagon.dual_eq
    Analytic.Patch.Hexagon.covered Moment.equivariantH h
  obtain ⟨e⟩ := hv.2.2.2.2.2.1
  have eb : direction z = ![3,9*t,3] := by
    rw [ez]; funext i; fin_cases i <;> simp [direction] <;> ring
  refine ⟨t,ht,he,ez,eb,by rw [eb]; rfl,by rw [eb]; exact hm,hv,?_,⟨diagonalHomeomorph.trans e⟩⟩
  obtain ⟨u,hu,heu,hh,hr⟩ := Comparison.hexagon
  have ez' := identify _ _ GoodCone.Hexagon.dual_eq z hz S _ hh
  have et : t = u := by
    have e1 := congrFun (ez.symm.trans ez') 1
    simp at e1
    linarith
  rw [hv.1,ez',← hh.2.2.2.2.1,hr,et]

#print axioms comparison_of_coordinates
end PolarVolumes.HexagonToric

namespace PolarVolumes.HexagonToric
open Transverse.Input Analytic Analytic.LinkIntegral Analytic.Patch Transverse Area Comparison
open scoped Matrix
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 26000
set_option synthInstance.maxHeartbeats 480000

/-- The chosen terminal datum realizes the punctured toric cone and its unit Einstein link. -/
theorem metricExistence :
    chosenH.realized ∧ PolarMinimum HexagonFan.fan ![1,3*chosenH.root] ∧
    let s := chosenH.seed
    let S := s.D.primal s.hz GoodCone.Hexagon.dual_eq height_one
    ∀ x, S.q ((3:ℝ) • x) = s.p x ∧
      jacobian s.p x = 9 * Real.exp (-S.ψ ((3:ℝ) • x)) := by
  refine ⟨⟨toricCone.1,toricCone.2.2.2.2,?_⟩,polar_minimum chosenH.comparison,chosenH.seed.scaling⟩
  exact global_cone chosenH.seed.chart Hexagon.covered chosenH.seed.hp Reduction.hexagon
    chosenH.seed.sectionData toricCone.2.2.1 Moment.equivariantH nextIndex
    hexagon_labels hexagon_bridge

/-- The same metric gives the contact generator and its geometric minimum. -/
theorem minimizingReeb :
    chosenH.realized ∧ PolarMinimum HexagonFan.fan ![1,3*chosenH.root] ∧
    ReebSlice.slice ray = direction '' interior HexagonFan.fan.body ∧
    chosenH.root ∈ Ioo (0:ℝ) 1 ∧ HexagonExact.poly chosenH.root = 0 ∧
    direction ![1,3*chosenH.root] = ![3,9*chosenH.root,3] ∧
    ![direction ![1,3*chosenH.root] 2,direction ![1,3*chosenH.root] 0,direction ![1,3*chosenH.root] 1] = ![3,3,9*chosenH.root] ∧
    GeometricMinimum chosenH.seed.chart Hexagon.covered chosenH.seed.hp := by
  obtain ⟨he,hm,_⟩ := metricExistence
  have eb : direction ![1,3*chosenH.root] = ![3,9*chosenH.root,3] := by
    funext i
    fin_cases i <;> simp [direction] <;> ring
  refine ⟨he,hm,ReebSlice.slice_eq _ _ GoodCone.Hexagon.dual_eq,
    chosenH.inside,chosenH.cubic,eb,by rw [eb]; rfl,?_⟩
  exact geometric_minimum chosenH.seed.chart Hexagon.covered chosenH.seed.hp HexagonFan.fan
    GoodCone.Hexagon.dual_eq chosenH.seed.sectionData chosenH.comparison
    (by rw [eb]; exact chosenH.minimal) (contact_torus _ _ _ Moment.equivariantH)

/-- The unique measure determined locally by the induced metric has this sphere ratio. -/
theorem sphereRatio :
    chosenH.realized ∧ PolarMinimum HexagonFan.fan ![1,3*chosenH.root] ∧
    GeometricMinimum chosenH.seed.chart Hexagon.covered chosenH.seed.hp ∧
    ∃! ν, ExactVolume chosenH.seed.chart Hexagon.covered chosenH.seed.hp HexagonFan.fan 3 ν ∧
      MetricRatio chosenH.seed.chart ν = (-20*chosenH.root^2 + 52*chosenH.root + 20)/243 := by
  obtain ⟨he,hm,_,_,_,_,_,hg⟩ := minimizingReeb
  obtain ⟨μ,hμ,hu⟩ := hg.2.2.1
  have hv := exact_volume chosenH.seed.chart Hexagon.covered chosenH.seed.hp HexagonFan.fan
    GoodCone.Hexagon.dual_eq chosenH.seed.sectionData chosenH.comparison μ hμ
  refine ⟨he,hm,hg,μ,⟨hv,?_⟩,fun ν hν => hu ν hν.1.1.2.1⟩
  exact hv.2.2.2.2.2.2.2.2.2.1.trans chosenH.formula

#print axioms metricExistence
#print axioms minimizingReeb
#print axioms sphereRatio
end PolarVolumes.HexagonToric

namespace PolarVolumes.HexagonToric
open Transverse.Input Analytic Analytic.LinkIntegral Analytic.Patch Transverse Area Comparison
open scoped Matrix
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 26000
set_option synthInstance.maxHeartbeats 480000

/-- Both rank interpretations on the smooth Einstein link of the certified minimizer. -/
theorem closureRank :
    chosenH.realized ∧ PolarMinimum HexagonFan.fan ![1,3*chosenH.root] ∧
    CertifiedHexagon chosenH.root ∧
    direction ![1,3*chosenH.root] = ![3,9*chosenH.root,3] ∧
    ![direction ![1,3*chosenH.root] 2,direction ![1,3*chosenH.root] 0,direction ![1,3*chosenH.root] 1] = ![3,3,9*chosenH.root] ∧
    GeometricMinimum chosenH.seed.chart Hexagon.covered chosenH.seed.hp ∧
    ActualRank chosenH.seed.chart Hexagon.covered chosenH.seed.hp 2 := by
  obtain ⟨he,hm,_,ht,eq,hb,ho,hg⟩ := minimizingReeb
  obtain ⟨hc,hr⟩ := hexagon_identified _ ht eq hb
  exact ⟨he,hm,hc,hb,ho,hg,actual_rank _ _ _ Moment.equivariantH height_one hg.2.1 hr⟩

/-- The degree of the measured sphere ratio violates (1.19) on this very link. -/
theorem msyVerdict :
    chosenH.realized ∧ PolarMinimum HexagonFan.fan ![1,3*chosenH.root] ∧
    CertifiedHexagon chosenH.root ∧
    GeometricMinimum chosenH.seed.chart Hexagon.covered chosenH.seed.hp ∧
    ActualRank chosenH.seed.chart Hexagon.covered chosenH.seed.hp 2 ∧
    DegreeDiscrepancy chosenH.seed.chart Hexagon.covered chosenH.seed.hp HexagonFan.fan 2 3 2 := by
  obtain ⟨he,hm,hc,_,_,hg,hr⟩ := closureRank
  obtain ⟨mu,hmv,_⟩ := sphereRatio.2.2.2
  refine ⟨he,hm,hc,hg,hr,discrepancy _ _ _ _ ⟨mu,hmv.1,?_⟩ (by norm_num) (by norm_num)⟩
  intro nu hn
  exact hg.2.2.1.unique hn.1.2.1 hmv.1.1.2.1

#print axioms closureRank
#print axioms msyVerdict
end PolarVolumes.HexagonToric

import Fwd.Dictionary
noncomputable section
namespace Fwd.Realization
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Levi Levi.Kaehler Area Transverse
open ConeHessian Dynamics Moment Comparison Patch
open PolarVolumes.Reduction.Patch (Coord U)
open scoped ENNReal ContDiff Manifold Real Topology Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 48000
set_option synthInstance.maxHeartbeats 900000
variable {ι : Type} [Fintype ι] {v : ι → PentagonToric.Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S) (cov : Covering v)
    (hp : ReebSlice.positive v (direction z))

abbrev dd (i : Patch v × U) := chart c cov hp i.1 i.2
def gg (i : Patch v × U) : P2Q.Field := fun x =>
  let F := liftChart c cov hp i.1 i.2 modelEquiv
  (normalizedMetric (c.choose ∘ i.1.write) (F x)).bilinearComp
    (fderiv ℝ F x) (fderiv ℝ F x)
abbrev xx (i : Patch v × U) := levelXi c cov hp i.1 i.2 modelEquiv
abbrev ee (i : Patch v × U) := levelEta c cov hp i.1 i.2 modelEquiv
def aa : C(Reduction.T,C(Section.level c.choose,Section.level c.choose)) :=
  action c.choose c.choose_spec.2.1

open P2Q
theorem qMetric : ChartMetric (dd c cov hp) (gg c cov hp) := by
  refine ⟨?_,fun i => chart_full c cov hp i.1 i.2,
    fun i => metric_smooth c cov hp i.1 i.2 modelEquiv,
    fun i => metric_symmetric c cov hp i.1 i.2 modelEquiv,
    fun i => metric_pos c cov hp i.1 i.2 modelEquiv,?_⟩
  · intro p
    obtain ⟨P,a,e⟩ := (Section.levelSpace (Section.potential_data cov c) hp cov).chart_mem_atlas p
    have h := (Section.levelSpace (Section.potential_data cov c) hp cov).mem_chart_source p
    rw [e] at h
    exact ⟨(P,a),h⟩
  · intro i j x hx
    exact ⟨switch_smooth c cov hp i.1 j.1 i.2 modelEquiv j.2 modelEquiv hx,
      ((einstein_atlas c cov hp i.1 i.2 modelEquiv).2.2.2.1
        j.1 j.2 modelEquiv x hx).1⟩

variable {σ : Reduction.Splitting v} (bridge : EquivariantBridge σ)
include bridge in
theorem qContact : ChartContact (dd c cov hp) (gg c cov hp) (xx c cov hp) (ee c cov hp) := by
  have h := (contact_torus c cov hp bridge).2.2.2.2.2.2.2.2
  constructor
  · intro i
    obtain ⟨hs,ha,_,he,hu,hr,hn,_⟩ := h.1 i.1 i.2 modelEquiv
    refine ⟨hs,ha,he,hu,hr,?_⟩
    intro x u hne hz
    obtain ⟨w,hw,_,hp⟩ := hn x u hne hz
    exact ⟨w,hw,hp⟩
  · intro i j x hx
    have o := (h.2 i.1 j.1 i.2 modelEquiv j.2 modelEquiv).1 x hx
    exact ⟨o.1,o.2.1⟩

include bridge in
theorem qTorus : ChartTorus (dd c cov hp) (gg c cov hp) (xx c cov hp) (ee c cov hp) (aa c) (direction z) := by
  obtain ⟨he,ha,hz,hs,hk,ho,_,_,hc,hi⟩ := contact_torus c cov hp bridge
  refine ⟨he.injective,ha,hz,hs,hk,?_,fun i j =>
    (hi i.1 j.1 i.2 modelEquiv j.2 modelEquiv).2⟩
  intro i p s h
  have h' : orbit c.choose c.choose_spec.2.1 z s p ∈ ((dd c cov hp) i).source := by
    rw [ho]
    exact h
  have hv := (hc i.1 i.2 modelEquiv).2.2.2.2.2.2.2 p s h'
  simp only [ho] at hv
  exact hv


#check qContact
#check qTorus
#print axioms qMetric
#print axioms qContact
#print axioms qTorus
end Fwd.Realization

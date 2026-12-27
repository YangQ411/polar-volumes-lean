import Fwd.ConeGeometry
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


variable [ChartedSpace Coord (Reduction.Link v)]
  [ChartedSpace Reduction.Radial.ConeModel (Reduction.Punctured v)]
  {σ : Reduction.Splitting v} {next : ι → ι}

theorem identify (bridge : EquivariantBridge σ) (H : SasakiEinstein c cov hp σ next)
    (ν : Measure (Section.level c.choose)) (hg : RiemannianMeasure c cov hp ν)
    (hf : IsFiniteMeasure ν) :
    letI := Section.levelSpace (Section.potential_data cov c) hp cov
    LinkMetric (dd c cov hp) (gg c cov hp) (xx c cov hp) (ee c cov hp) (aa c) (direction z) ν := by
  let _ := Section.levelSpace (Section.potential_data cov c) hp cov
  let _ := analyticSpace cov
  obtain ⟨_,_,_,_,_,ht,hsc,hp',hne,_,_,_,_,hrad,_⟩ := H
  obtain ⟨hc,hm,hd,hy,_,_,_,_,_,_,_,δ,hδ,_⟩ := hrad.1
  let _ : T2Space (Section.level (Section.potential c)) := ht
  let _ : SecondCountableTopology (Section.level (Section.potential c)) := hsc
  let _ : Nonempty (Section.level (Section.potential c)) := hne
  let _ : PathConnectedSpace (Section.level (Section.potential c)) := hp'
  let _ : BorelSpace (Section.level (Section.potential c)) := ⟨borelLevel c⟩
  have hv : P2Q.GramVolume (dd c cov hp) (gg c cov hp) ν :=
    ⟨borelLevel c,hf,fun i => hg i.1 i.2 modelEquiv⟩
  refine ⟨hne,isCompact_iff_compactSpace.mp hc,inferInstance,ht,hsc,hm,hd,?_,
    qMetric c cov hp,qContact c cov hp bridge,qTorus c cov hp bridge,
    ⟨hv,@gramTransportDiff _ _ _ _ ⟨borelLevel c⟩ hsc hne _ _ ν (qMetric c cov hp) hv⟩,_,_,_,_,_,_,_,_,cone c cov hp,
    analyticSpace cov,hy,?_,δ,?_,hrad.2.1,hrad.2.2.1⟩
  · intro p
    obtain ⟨P,a,e⟩ := (Section.levelSpace (Section.potential_data cov c) hp cov).chart_mem_atlas p
    exact ⟨(P,a),e⟩
  · exact fun p => ⟨((cov p).choose,0),rfl⟩
  · exact fun r p => hδ (Real.log r.val) p

#check identify
#print axioms identify
end Fwd.Realization

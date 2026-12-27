import Geo.TransportCharts
import Geo.TransportCone
noncomputable section
namespace Geo.Forward.Link
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Geo.Transport
open MeasureTheory Set TopologicalSpace Filter IsManifold
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (ℝ × Domain) ≃L[ℝ] V)



def physical (M : Type) [TopologicalSpace M] :
    OpenPartialHomeomorph (ℝ × M) (ℝ × M) :=
  expChart.prod (OpenPartialHomeomorph.refl M)

theorem physicalSource :
    (physical M).source = univ ∧ (physical M).target = {p : ℝ × M | 0 < p.1} := by
  constructor
  · exact Set.eq_univ_of_forall (fun _ => ⟨trivial,trivial⟩)
  · exact Set.ext fun _ => ⟨fun hx => hx.1,fun hx => ⟨hx,trivial⟩⟩

abbrev product := (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Coord))

theorem physicalFw :
    let _ := h.charts L
    ContMDiff 𝓘(ℝ,V) product ∞ (physical M) := by
  let _ := h.charts L
  dsimp only
  intro p
  let i := h.idx p.2
  have d := (h.fw L i).contMDiffAt ((A D i).open_source.mem_nhds (h.idx_cone p))
  have df := ((contMDiffAt_prod_module_iff (A D i)).mp d).1
  exact df.prodMk (h.projection L p)

theorem physicalBw :
    let _ := h.charts L
    ContMDiffOn product 𝓘(ℝ,V) ∞ (physical M).symm (physical M).target := by
  let _ := h.charts L
  let _ := h.manifold
  dsimp only
  intro p hp
  let i := h.idx p.2
  have hi : p.2 ∈ (D i).source := h.idx_mem _
  have hc : ContMDiffOn 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) ∞ (D i) (D i).source := by
    rw [show D i = chartAt Coord p.2 from (h.idx_eq p.2).symm]
    exact contMDiffOn_chart
  have d := (modelEquiv.contDiff.contMDiff _).comp p.2 (hc.contMDiffAt ((D i).open_source.mem_nhds hi))
  let F := fun x : ℝ × M => (x.1,modelEquiv (D i x.2))
  have z : ContMDiffAt product 𝓘(ℝ,ℝ × Domain) ∞ F p :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,d.comp p contMDiffAt_snd⟩
  have ht : F p ∈ (A D i).target := ⟨hp.1,(Vol.chart D i).map_source (by simpa using hi)⟩
  have t := ((h.bw L i).contMDiffAt ((A D i).open_target.mem_nhds ht)).comp p z
  apply ContMDiffAt.contMDiffWithinAt
  apply t.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt (x:=p) ((D i).open_source.mem_nhds hi)] with x hx
  change (Real.log x.1,x.2) = (Real.log x.1,(Vol.chart D i).symm (Vol.chart D i x.2))
  have hm : x.2 ∈ (Vol.chart D i).source := by rw [Vol.source]; exact hx
  rw [(Vol.chart D i).left_inv hm]

theorem physicalChart (i : J) (x : ℝ × M) :
    A D i x = ((physical M x).1,Vol.chart D i (physical M x).2) := rfl

theorem dilation (i : J) (x : ℝ × M) :
    HasDerivAt (fun t => A D i (t+x.1,x.2))
      ((Real.exp x.1,(0:Domain)) : ℝ × Domain) 0 := by
  have e := ((hasDerivAt_id' (0:ℝ)).add_const x.1).exp
  have z : HasDerivAt (fun t => Real.exp (t+x.1)) (Real.exp x.1) 0 := by simpa using e
  exact z.prodMk (hasDerivAt_const _ (Vol.chart D i x.2))

theorem dilationRadial (i : J) (x : ℝ × M) :
    HasDerivAt (fun t => A D i (t+x.1,x.2)) (radialMap (A D i x)) 0 := by
  have he : radialMap (A D i x) = (Real.exp x.1,(0 : Domain)) := by
    change Real.exp x.1 • ((1:ℝ),(0 : Domain)) = _
    simp
  rw [he]
  exact dilation i x

end Geo.Forward.Link
#print axioms Geo.Forward.Link.dilationRadial
#print axioms Geo.Forward.Link.physicalFw
#print axioms Geo.Forward.Link.physicalBw
#print axioms Geo.Forward.Link.dilation

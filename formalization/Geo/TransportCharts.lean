import Geo.ForwardEligible
import Geo.TransportUnit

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

include h in
theorem overlap (i j : J) (x : ℝ × Domain)
    (hx : x ∈ (A D i).target) (hy : (A D i).symm x ∈ (A D j).source) :
    ContDiffAt ℝ ∞ (A D j ∘ (A D i).symm) x := by
  obtain ⟨s,hs⟩ := h.torus.2.2.2.1 0
  have hm : a (radians s) ((D i).symm (modelEquiv.symm x.2)) ∈ (D j).source := by
    rw [hs,h.torus.2.2.1]
    have q : (D i).symm (modelEquiv.symm x.2) ∈ (Vol.chart D j).source := hy.2
    simpa using q
  have z := (h.torus.2.2.2.2.2.2 i j).1 s x.2 hm
  have hz := z.comp x ((contDiffAt_const (c:=s)).prodMk contDiffAt_snd)
  have hp : 0 < x.1 := hx.1
  have t : ContDiffAt ℝ ∞ (fun y : ℝ × Domain => Real.exp (Real.log y.1)) x :=
    (contDiffAt_fst.log hp.ne').exp
  have eq : A D j ∘ (A D i).symm =
      fun y => (Real.exp (Real.log y.1),inChart D a i j (radians s) y.2) := by
    funext y
    simp only [inChart,hs,h.torus.2.2.1]
    rfl
  rw [eq]
  exact t.prodMk hz

def B (D : J → OpenPartialHomeomorph M Coord) (L : (ℝ × Domain) ≃L[ℝ] V) (i : J) :=
  (A D i).trans L.toHomeomorph.toOpenPartialHomeomorph

@[instance_reducible] def charts (h : Link k D g ξ η a b ν) (L : (ℝ × Domain) ≃L[ℝ] V) :
    ChartedSpace V (ℝ × M) where
  atlas := range (B D L)
  chartAt x := B D L (h.idx x.2)
  mem_chart_source x := ⟨h.idx_cone x,trivial⟩
  chart_mem_atlas _ := ⟨_,rfl⟩

theorem smoothAtlas :
    let _ := h.charts L
    IsManifold 𝓘(ℝ,V) ∞ (ℝ × M) := by
  let _ := h.charts L
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ y hy
  have hi : L.symm y ∈ (A D i).target := hy.1.1.2
  have hj : (A D i).symm (L.symm y) ∈ (A D j).source := hy.1.2.1
  exact (L.contDiff.contDiffAt.comp y ((h.overlap i j _ hi hj).comp y
    L.symm.contDiff.contDiffAt)).contDiffWithinAt

theorem fw (i : J) :
    let _ := h.charts L
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ × Domain) ∞ (A D i) (A D i).source := by
  let _ := h.charts L
  let _ := h.smoothAtlas L
  have hb : B D L i ∈ maximalAtlas 𝓘(ℝ,V) ∞ (ℝ × M) :=
    subset_maximalAtlas (show B D L i ∈ atlas V (ℝ × M) from ⟨_,rfl⟩)
  dsimp only
  intro p hp
  have eq : ⇑(A D i) = L.symm ∘ B D L i := by
    funext x
    exact (L.symm_apply_apply _).symm
  have he := contMDiffAt_of_mem_maximalAtlas hb (x:=p) ⟨hp,trivial⟩
  rw [eq]
  exact ((L.symm.contDiff.contMDiff _).comp p he).contMDiffWithinAt

theorem bw (i : J) :
    let _ := h.charts L
    ContMDiffOn 𝓘(ℝ,ℝ × Domain) 𝓘(ℝ,V) ∞ (A D i).symm (A D i).target := by
  let _ := h.charts L
  let _ := h.smoothAtlas L
  have hb : B D L i ∈ maximalAtlas 𝓘(ℝ,V) ∞ (ℝ × M) :=
    subset_maximalAtlas (show B D L i ∈ atlas V (ℝ × M) from ⟨_,rfl⟩)
  dsimp only
  intro p hp
  have eq : ⇑(A D i).symm = (B D L i).symm ∘ L := by
    funext x
    exact congrArg (A D i).symm (L.symm_apply_apply x).symm
  have ht : L p ∈ (B D L i).target := by
    refine ⟨trivial,?_⟩
    change L.symm (L p) ∈ (A D i).target
    rwa [L.symm_apply_apply]
  have he := contMDiffAt_symm_of_mem_maximalAtlas hb ht
  rw [eq]
  exact (he.comp p (L.contDiff.contMDiff _)).contMDiffWithinAt


theorem inclusion :
    let _ := h.charts L
    ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,V) ∞ (fun y : M => ((0:ℝ),y)) := by
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let _ := h.manifold
  dsimp only
  intro y
  let i := h.idx y
  have hi : y ∈ (D i).source := h.idx_mem _
  have hc : ContMDiffOn 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) ∞ (D i) (D i).source := by
    rw [show D i = chartAt Coord y from (h.idx_eq y).symm]
    exact contMDiffOn_chart
  have d := (modelEquiv.contDiff.contMDiff _).comp y (hc.contMDiffAt ((D i).open_source.mem_nhds hi))
  have z : ContMDiffAt 𝓘(ℝ,Coord) 𝓘(ℝ,ℝ × Domain) ∞
      (fun x => A D i (0,x)) y :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_const (c:=Real.exp 0),d⟩
  have t := ((h.bw L i).contMDiffAt ((A D i).open_target.mem_nhds
    ((A D i).map_source (h.idx_cone (0,y))))).comp y z
  apply t.congr_of_eventuallyEq
  filter_upwards [(D i).open_source.mem_nhds hi] with x hx
  exact ((A D i).left_inv (x:=(0,x)) ⟨trivial,by simpa using hx⟩).symm

theorem projection :
    let _ := h.charts L
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,Coord) ∞ (Prod.snd : ℝ × M → M) := by
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let _ := h.manifold
  dsimp only
  intro y
  let i := h.idx y.2
  have hi : y.2 ∈ (D i).source := h.idx_mem _
  have hc : ContMDiffOn 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) ∞ (D i).symm (D i).target := by
    rw [show D i = chartAt Coord y.2 from (h.idx_eq y.2).symm]
    exact contMDiffOn_chart_symm
  have dz := (h.fw L i).contMDiffAt ((A D i).open_source.mem_nhds (h.idx_cone y))
  have ds := (contMDiffAt_prod_module_iff (A D i)).mp dz |>.2
  have d := (modelEquiv.symm.contDiff.contMDiff _).comp y ds
  let f := fun p : ℝ × M => modelEquiv.symm (A D i p).2
  have ef (p) : f p = D i p.2 := modelEquiv.symm_apply_apply _
  have hm : f y ∈ (D i).target := by rw [ef]; exact (D i).map_source hi
  have t := (hc.contMDiffAt ((D i).open_target.mem_nhds hm)).comp y d
  apply t.congr_of_eventuallyEq
  filter_upwards [(A D i).open_source.mem_nhds (h.idx_cone y)] with x hx
  exact (congrArg Prod.snd ((A D i).left_inv hx)).symm

end Geo.Forward.Link
#print axioms Geo.Forward.Link.inclusion
#print axioms Geo.Forward.Link.projection
#print axioms Geo.Forward.Link.smoothAtlas
#print axioms Geo.Forward.Link.fw
#print axioms Geo.Forward.Link.bw

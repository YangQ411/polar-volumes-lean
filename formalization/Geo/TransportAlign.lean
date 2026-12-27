import Geo.TransportCharts
import Geo.ForwardReference
import Geo.TransportAt
import Geo.Atlas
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


open Geo.Transport.Reference Geo.Transport.Window P2B P3A P3
variable (d : RealData D g ξ a)

def canonical (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
    (L : (ℝ × Domain) ≃L[ℝ] V) :
    let _ := h.charts L
    let _ := h.coneAction
    Reference V (ℝ × M) J (ℝ × Domain) b (fun x => Real.exp x.1) := by
  let _ := h.charts L
  let _ := h.coneAction
  let _ := h.smoothAtlas L
  exact h.ref d (h.fw L) (h.bw L)

def μ (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) : (ℝ × M) → P6.Dual :=
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ (ℝ × Domain)
  let _ := h.charts L
  (h.canonical d L).moment

theorem common :
    let _ := h.charts L
    let _ := h.coneAction
    (h.canonical d L).moment = h.μ d := by rfl

theorem differential (p : ℝ × M) :
    let _ := h.charts L
    let _ := h.coneAction
    let _ := h.smoothAtlas L
    ((h.canonical d L).w (h.idx p.2)).D (std V p) p = L.toContinuousLinearMap := by
  let _ := h.charts L
  let _ := h.coneAction
  let _ := h.smoothAtlas L
  let i := h.idx p.2
  have hi : p ∈ (A D i).source := h.idx_cone _
  have eq : B D L i ∘ (A D i).symm =ᶠ[𝓝 (A D i p)] L := by
    filter_upwards [(A D i).open_target.mem_nhds ((A D i).map_source hi)] with x hx
    change L (A D i ((A D i).symm x)) = L x
    rw [(A D i).right_inv hx]
  exact (L.hasFDerivAt.congr_of_eventuallyEq eq).fderiv

theorem align (y : M) :
    let _ := h.coneAction
    ∃ L : (ℝ × Domain) ≃L[ℝ] Model,
      let _ := h.charts L
      let _ := h.smoothAtlas L
      (h.canonical d L).Aligned (0,y) := by
  let _ := h.coneAction
  let p : ℝ × M := (0,y)
  let i := h.idx y
  let x := A D i p
  have hx : x ∈ Fwd.Warp.region (Vol.chart D i).target :=
    ⟨Real.exp_pos _,(Vol.chart D i).map_source (h.idx_cone p).2⟩
  have dim : Module.finrank ℝ (ℝ × Domain) = 6 := by
    rw [Module.finrank_prod,← modelEquiv.toLinearEquiv.finrank_eq,h.dimension]
    simp
  have law := coneLaws (d.cone i) (d.parallel i) hx
  obtain ⟨L,hg,hj⟩ := law.frame dim
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  have t := q.change (std Model p) (p:=p) (mem_chart_source _ _) i (h.idx_cone p)
  have s := (q.w i).left (std Model p) (p:=p) (h.idx_cone p) (mem_chart_source _ _)
  have he : (q.w i).D (std Model p) p = L.toContinuousLinearMap := h.differential L d p
  rw [he] at s
  refine ⟨L,by simp [Model],Real.exp_zero,?_,?_⟩
  · intro u v
    obtain ⟨u,rfl⟩ := L.surjective u
    obtain ⟨v,rfl⟩ := L.surjective v
    have a := (t.metric (L u) (L v)).symm
    rw [show (std Model p).D (q.w i) p (L u) = u from s u,show (std Model p).D (q.w i) p (L v) = v from s v] at a
    exact a.trans (hg _ _).symm
  · intro u
    obtain ⟨u,rfl⟩ := L.surjective u
    have a := t.complex (L u)
    rw [show (std Model p).D (q.w i) p (L u) = u from s u] at a
    have inv := (std Model p).left (q.w i) (p:=p) (mem_chart_source _ _) (h.idx_cone p)
    rw [he] at inv
    exact (inv _).symm.trans ((congrArg L a.symm).trans (hj u))

end Geo.Forward.Link
#print axioms Geo.Forward.Link.align

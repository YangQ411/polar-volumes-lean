import Geo.TransportAlign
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



def StrongFrame (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
    (μ : ℝ × M → P6.Dual) (y : M) : Prop :=
  let _ := h.coneAction
  ∃ (_ : ChartedSpace Model (ℝ × M)) (_ : IsManifold 𝓘(ℝ,Model) ∞ (ℝ × M))
    (t : Base (ℝ × M) Model) (c : AtUnit t b μ (fun p => Real.exp p.1))
    (fw : ∀ i, ContMDiffOn 𝓘(ℝ,Model) 𝓘(ℝ,ℝ × Domain) ∞ (A D i) (A D i).source)
    (bw : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ × Domain) 𝓘(ℝ,Model) ∞ (A D i).symm (A D i).target),
      t.p = (0,y) ∧
      (∀ x u, (c.C x).mu u =ᶠ[𝓝 (c.C x).x] fun z => μ ((t.A.c x).symm z) u) ∧
      (∀ x, ContDiffAt ℝ ∞ (μ ∘ (t.A.c x).symm) (c.C x).x) ∧
      μ = (h.ref d fw bw).moment ∧
      ∃ ha : (h.ref d fw bw).Aligned (0,y), t = ha.base ∧ ∀ x, c.C x = ha.unitData.C x

theorem both (y : M) :
    let _ := h.coneAction
    FrameAt (fun y => (0,y)) Prod.snd b (h.μ d) (fun p => Real.exp p.1) 𝓘(ℝ,Coord) y ∧
      h.StrongFrame d (h.μ d) y := by
  let _ := h.coneAction
  obtain ⟨L,ha⟩ := h.align d y
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  have H : q.Aligned (0,y) := ha
  refine ⟨⟨Model,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,h.charts L,
    h.smoothAtlas L,H.base,rfl,⟨H.unitData⟩,h.inclusion L,h.projection L⟩,
    ⟨h.charts L,h.smoothAtlas L,H.base,H.unitData,h.fw L,h.bw L,rfl,?_,?_,rfl,H,rfl,fun _ => rfl⟩⟩
  · intro x u
    exact q.germ (std Model x) (p:=x) (mem_chart_source _ _) u
  · intro x
    exact q.smoothM (std Model x) ((chartAt Model x).map_source (mem_chart_source _ _))

theorem continuousMoment : Continuous (h.μ d) := by
  let _ := h.coneAction
  obtain ⟨y⟩ := h.inhabited
  obtain ⟨L,_⟩ := h.align d y
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  rw [continuous_iff_continuousAt]
  intro p
  let e := std Model p
  have hp : p ∈ e.c.source := mem_chart_source _ _
  have hd := (q.smoothM e (e.c.map_source hp)).continuousAt.comp (e.forward hp).continuousAt
  apply hd.congr
  filter_upwards [e.c.open_source.mem_nhds hp] with x hx
  simp only [Function.comp_apply,e.c.left_inv hx]
  rfl

theorem realize :
    let _ := h.coneAction
    ∃ μ : ℝ × M → P6.Dual, Continuous μ ∧ (∀ p, μ p b = (Real.exp p.1)^2/2) ∧
      (∀ p, μ p = (Real.exp p.1)^2 • μ (0,p.2)) ∧ (∀ t : T, ∀ p, μ (t • p) = μ p) ∧
      (∀ y, FrameAt (fun y => (0,y)) Prod.snd b μ (fun p => Real.exp p.1) 𝓘(ℝ,Coord) y) ∧
      (∀ y, h.StrongFrame d μ y) ∧ μ = h.μ d := by
  let _ := h.coneAction
  obtain ⟨y⟩ := h.inhabited
  obtain ⟨L,ha⟩ := h.align d y
  let _ := h.charts L
  let _ := h.smoothAtlas L
  have H : (h.canonical d L).Aligned (0,y) := ha
  exact ⟨h.μ d,h.continuousMoment d,H.unitData.level,h.homogeneous d (h.fw L) (h.bw L),
    H.unitData.invariance,fun z => (h.both d z).1,fun z => (h.both d z).2,rfl⟩

end Geo.Forward.Link
#print axioms Geo.Forward.Link.both
#print axioms Geo.Forward.Link.realize

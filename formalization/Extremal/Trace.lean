import Extremal.TraceChange
import Extremal.TraceFrame
import Geo.TransportRealize
import Geo.Destination
noncomputable section
namespace Extremal
open Geo Geo.Transport Geo.Forward P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter P3A
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


variable {W : Finset (Z 3)}

theorem facet_value {n : Z 3} (hn : n ∈ W) :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W →
    ∃ i p, p ∈ region (Vol.chart D i).target ∧ div (d.conn i) (negJ h d i (ivec n)) p = 2 := by
  let _ := h.action
  let _ := h.coneAction
  let _ := h.compact
  let _ := h.connected
  let _ := h.t2
  let _ := h.count
  let _ := h.continuous
  let _ := h.coneContinuous
  let _ := h.coneFaithful
  dsimp only
  intro G
  obtain ⟨y,hy⟩ := isolated_label G.out.link.toPolyhedral hn
  obtain ⟨l,hl⟩ := G.level
  obtain ⟨L,ha⟩ := h.align d y
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  have H : q.Aligned (0,y) := ha
  have c : AtUnit H.base b (h.μ d) radius := H.unitData
  have pr : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Coord) ∞ l.pr := by rw [hl]; exact h.projection L
  have right (x : ℝ × M) (hx : radius x = 1) : inclusion (l.pr x) = x := by
    rw [hl]
    exact Prod.ext (Real.exp_injective (Real.exp_zero.trans hx.symm)) rfl
  obtain ⟨s,hs⟩ := frame_of_single c l (y:=y) rfl G.unit right (h.inclusion L) pr hy
  let i := h.idx y
  let p : ℝ × M := (0,y)
  refine ⟨i,A D i p,(A D i).map_source (h.idx_cone p),?_⟩
  rw [← hs]
  exact div_frame H s (i:=i) (h.idx_cone p) (d.conn i)

/-- The half divergence is a linear form, normalized by the supplied Reeb field
and primitive supporting generators. -/
theorem height (hf : ∀ i p, p ∈ region (Vol.chart D i).target → RicciFlat (d.conn i) p) :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W → ∃ L : P6.Dual, L b = 3 ∧ (∀ n ∈ W, L (ivec n) = 1) ∧
      ∀ i p, p ∈ region (Vol.chart D i).target → ∀ u : E 3,
      div (d.conn i) (negJ h d i u) p = 2 * L u := by
  let _ := h.action
  let _ := h.coneAction
  dsimp only
  intro G
  obtain ⟨L,hb,ht⟩ := height_trace h d hf
  refine ⟨L,hb,?_,ht⟩
  intro n hn
  obtain ⟨i,p,hp,hv⟩ := facet_value h d hn G
  rw [ht i p hp] at hv
  linarith only [hv]

end Extremal
#print axioms Extremal.height

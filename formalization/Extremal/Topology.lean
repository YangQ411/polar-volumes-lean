import Extremal.TopCount
import Geo.TransportAlign
import Geo.Destination

noncomputable section
namespace Extremal
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3500
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
open P2B P3A

/-- The facet count is bounded by the second rational singular Betti
number of the original link plus the torus dimension. -/
theorem topology (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) {W : Finset (Z 3)} :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W → W.card ≤ k + 3 := by
  let _ := h.action
  let _ := h.coneAction
  dsimp only
  intro G
  let _ := h.compact
  let _ := h.connected
  let _ := h.t2
  let _ := h.count
  let _ := h.continuous
  let _ := h.coneContinuous
  let _ := h.coneFaithful
  obtain ⟨l,e⟩ := G.level
  have out : Output 𝓘(ℝ,Coord) inclusion l.pr (h.μ d) radius b W := by rw [e]; exact G.out
  have ch (y : M) : patch (h.μ d ∘ inclusion) W y := by
    rcases Singular.models l out y with f | ⟨n,⟨s⟩⟩ | ⟨n,k,⟨c⟩⟩
    · exact free_patch out.link (Classical.choice (out.products y f))
    · exact side_patch out.link s
    · exact corner_patch out.link c
  exact facet_bound out.link h.betti ch (fun y => (Singular.singularOverlap l out y).1)
    (fun y => (Singular.singularOverlap l out y).2)
end Extremal
#check Extremal.topology
#print axioms Extremal.topology

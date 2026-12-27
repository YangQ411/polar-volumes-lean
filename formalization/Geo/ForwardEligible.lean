import Geo.Transport
import Geo.ForwardLink
import Geo.ForwardAction
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}

variable {k : ℕ}

def Eligible (k : ℕ) (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M) : Prop :=
  Link k D g ξ η a b ν ∧ ∃ d : Geo.Transport.RealData D g ξ a,
    ∀ i p, p ∈ region (Vol.chart D i).target → Fwd.Warp.RicciFlat (d.conn i) p

namespace Link

def idx (h : Link k D g ξ η a b ν) (p : M) : J := (h.preferred p).choose
theorem idx_eq (h : Link k D g ξ η a b ν) (p : M) :
    chartAt Coord p = D (h.idx p) := (h.preferred p).choose_spec

theorem idx_mem (h : Link k D g ξ η a b ν) (p : M) :
    p ∈ (D (h.idx p)).source := by
  rw [← h.idx_eq]
  exact mem_chart_source _ _

theorem idx_cone (h : Link k D g ξ η a b ν) (x : ℝ × M) :
    x ∈ (A D (h.idx x.2)).source := by
  refine ⟨trivial,?_⟩
  simpa using h.idx_mem x.2

end Link
end Geo.Forward
#print axioms Geo.Forward.Link.idx_cone


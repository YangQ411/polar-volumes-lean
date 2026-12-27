import Geo.ForwardEligible
import Geo.ForwardReal
import Geo.CurvatureLaw
import Fwd.Forward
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

theorem ofForward (h : Fwd.LinkMetric D g ξ η a b ν) (hs : SimplyConnectedSpace M)
    (hb : P2Link.betti M k) : Eligible k D g ξ η a b ν := by
  have q := ofLinkMetric h hs hb
  obtain ⟨_,_,_,_,_,_,_,_,hm,_,ht,_,Y,ty,E,B,f,A₀,L,l,hc,_⟩ := h
  refine ⟨q,realData hm hc ht,?_⟩
  intro i p hp
  have h₁ := normalPull hm hc i hp.1
  have h₂ : L i p ∈ (B i).target := (hc.2.2.2.1 i _ hp.1 p.2).2.1
  have h₃ := hc.2.2.1 i _ h₂
  apply Geo.curvature (C := levi (warped (g i))) (L := L i) (f := f i)
    ((warpedCone hm i).regular p hp) h₁.smooth h₁.invert h₃.1 _ h₃.2.2.2.2.2
  · filter_upwards [continuousAt_fst (Ioi_mem_nhds hp.1)] with x hx
    exact normalTransport hm hc i hx
  · filter_upwards [(B i).open_target.mem_nhds h₂] with x hx
    exact matrixPos hc i hx
end Geo.Forward

namespace Geo
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace
open PolarVolumes.Reduction.Patch (Coord)
open scoped Real IntermediateField
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 65000
set_option maxRecDepth 3000

/-- L1. Single elimination of the accepted same-tuple degree assertion. -/
theorem witness (k : ℕ) :
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M)
    (_ : ChartedSpace Coord M) (K : Type) (D : K → OpenPartialHomeomorph M Coord)
    (g : K → P2Q.Field) (ξ : K → Domain → Domain) (η : K → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M),
      Forward.Eligible k D g ξ η a b ν ∧ Fwd.LinkMetric D g ξ η a b ν ∧
      SimplyConnectedSpace M ∧ P2Link.betti M k ∧
      ν univ ≠ ⊤ ∧ 0 < (ν univ).toReal / π^3 ∧
      IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
      Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*k^2+k+1 := by
  obtain ⟨M,tm,mm,cm,K,D,g,ξ,η,a,b,ν,h,hs,hb,ha,hd⟩ := Fwd.attainment k
  have q := Forward.ofForward h hs hb
  exact ⟨M,tm,mm,cm,K,D,g,ξ,η,a,b,ν,q,h,hs,hb,q.1.laws.1.total.2.ne,q.1.laws.1.normalized,ha,hd⟩
end Geo
#check Geo.witness
#print axioms Geo.witness


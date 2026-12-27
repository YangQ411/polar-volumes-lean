import Geo.TransportRealize
import Geo.ForwardWitness
import Geo.Destination
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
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


open Geo.Transport
def Reduced (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) : Prop :=
  let _ := h.action
  let _ := h.coneAction
  (∃ W, Geometry (h.μ d) b W) ∧ ∀ y, h.StrongFrame d (h.μ d) y

theorem linkReduction (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) :
    Reduced h d := by
  let _ := h.action
  let _ := h.coneAction
  obtain ⟨μ,hc,hl,hs,hi,hf,hg,he⟩ := h.realize d
  subst μ
  exact ⟨fromFrames h _ b hc hl hs hi hf,hg⟩

def Applied (k : ℕ) (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M) : Prop :=
  ∃ h : Link k D g ξ η a b ν, Vol.Laws D g ν ∧
    (∀ t, Measure.map (a t) ν = ν) ∧
    (∃ d : RealData D g ξ a, (∀ i p, p ∈ Fwd.Warp.region (Vol.chart D i).target →
      Fwd.Warp.RicciFlat (d.conn i) p) ∧ Reduced h d) ∧
    ∀ d : RealData D g ξ a, Reduced h d

theorem applyEligible (h : Eligible k D g ξ η a b ν) : Applied k D g ξ η a b ν := by
  obtain ⟨l,d,hd⟩ := h
  exact ⟨l,l.laws.1,l.laws.2,⟨d,hd,linkReduction l d⟩,linkReduction l⟩
end Geo.Forward

namespace Geo
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace
open PolarVolumes.Reduction.Patch (Coord)
open scoped Real IntermediateField
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 64000

theorem reduction (k : ℕ) :
    (∀ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M)
       (_ : ChartedSpace Coord M) (J : Type) (D : J → OpenPartialHomeomorph M Coord)
       (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
       (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M),
       Forward.Eligible k D g ξ η a b ν → Forward.Applied k D g ξ η a b ν) ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M)
      (_ : ChartedSpace Coord M) (J : Type) (D : J → OpenPartialHomeomorph M Coord)
      (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
      (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M),
      Forward.Eligible k D g ξ η a b ν ∧ Forward.Applied k D g ξ η a b ν ∧
      SimplyConnectedSpace M ∧ P2Link.betti M k ∧
      ν univ ≠ ⊤ ∧ 0 < (ν univ).toReal / π^3 ∧
      IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
      Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*k^2+k+1 := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => Forward.applyEligible,?_⟩
  obtain ⟨M,tm,mm,cm,J,D,g,ξ,η,a,b,ν,h,_,hrest⟩ := witness k
  exact ⟨M,tm,mm,cm,J,D,g,ξ,η,a,b,ν,h,Forward.applyEligible h,hrest⟩
end Geo
#check @Geo.reduction
#print axioms Geo.reduction

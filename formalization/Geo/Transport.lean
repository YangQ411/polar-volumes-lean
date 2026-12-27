import Geo.Volume
import QTorus
import Fwd.Intrinsic

noncomputable section
namespace Geo.Transport
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open PolarVolumes.Reduction.Patch (Coord)
open Fwd.Warp

/-- Ordinary real cone coordinates over a possibly non-global link atlas.
The coordinate overlap is included in the action condition at the identity. -/
structure RealData {M K : Type} [TopologicalSpace M]
    (D : K → OpenPartialHomeomorph M Coord) (g : K → P2Q.Field)
    (ξ : K → Domain → Domain) (a : C(Reduction.T,C(M,M))) where
  conn : K → Fwd.Warp.Conn (ℝ × Domain)
  J : K → Fwd.Warp.ComplexField Domain
  cone : ∀ i, Fwd.Warp.Cone (Geo.Vol.chart D i).target (g i) (conn i)
  parallel : ∀ i, Fwd.Warp.Parallel (Geo.Vol.chart D i).target (g i) (conn i) (J i)
  xi : ∀ i x, x ∈ (Geo.Vol.chart D i).target → Fwd.Warp.xi (J i) x = ξ i x
  action : ∀ i j t x, x ∈ (Geo.Vol.chart D i).target →
    a t ((Geo.Vol.chart D i).symm x) ∈ (D j).source →
    Fwd.Warp.PreservesAt (g i) (g j) (J i) (J j) (P2Q.inChart D a i j t) x

end Geo.Transport

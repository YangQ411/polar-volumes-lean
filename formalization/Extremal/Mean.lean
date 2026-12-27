import Extremal.TraceHorizontal
import Extremal.TraceField
import Extremal.Gram
import Extremal.DivIntegral
import Extremal.PatchIntegral
import Extremal.Partition
import Geo.Destination
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open scoped ENNReal Real Matrix ContDiff Classical
namespace Extremal
set_option maxHeartbeats 2400000
set_option maxRecDepth 2000
open Geo Geo.Transport Geo.Forward P3A Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped Topology Manifold
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

open Fwd.Warp

theorem mean (L : P6.Dual)
    (hd : ∀ i p, p ∈ region (Vol.chart D i).target → ∀ u : E 3,
      div (d.conn i) (negJ h d i u) p = 2 * L u)
    (hm : Continuous (h.μ d)) (u : E 3) :
    (∫ y, (2 * L u - 6 * (2 * h.μ d (Geo.Forward.inclusion y) u)) ∂ν) = 0 := by
  let B := fun y => 2 * L u - 6 * (2 * h.μ d (Geo.Forward.inclusion y) u)
  have hb : Continuous B := by unfold B Geo.Forward.inclusion;fun_prop
  let Z := Zfield h d u
  have hz (i) : ContDiff ℝ ∞ (Z i) := Zsmooth h d u i
  refine partition h Z (fun i => (hz i).continuous) (Zchange h d u) B hb ?_
  intro i φ hφ hc
  rw [integrate_chart h i B hb Z (hz i).continuous φ hφ]
  refine int_weight _ _ _ (density_smooth h i) hφ hc (hz i) (B ∘ (Vol.chart D i).symm) ?_
  intro x
  rw [density_trace h i x (Z i x) (hConn d i x (Z i x)) (hCompat h d i x (Z i x))]
  have he := horizontal h d i x u
  rw [hd i (1,x) ⟨by exact zero_lt_one,toTarget h _ _⟩] at he
  change 2 * L u = 6 * (2 * h.μ d (Geo.Forward.inclusion ((Vol.chart D i).symm x)) u) +
    LinearMap.trace ℝ Domain (fderiv ℝ (Z i) x).toLinearMap +
    LinearMap.trace ℝ Domain (hConn d i x (Z i x)).toLinearMap at he
  dsimp only [B,Function.comp_apply]
  rw [he]
  ring

end Extremal
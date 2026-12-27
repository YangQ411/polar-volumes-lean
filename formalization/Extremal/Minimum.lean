import Extremal.Polygon
import Geo.Results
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

theorem tangent (t : ℝ) (ht : 0 < t) : 1 + (6 - 6 * t)/2 ≤ (t^3)⁻¹ := by
  rw [← one_div,le_div_iff₀ (by positivity : 0 < t^3)]
  have hp := mul_nonneg (sq_nonneg (t-1)) (by positivity : 0 ≤ 3*t^2+2*t+1)
  linarith

theorem mean_bound [CompactSpace M] [BorelSpace M] [IsFiniteMeasure ν]
    (f : M → ℝ) (hc : Continuous f) (hp : ∀ y, 0 < f y)
    (he : (∫ y, (6 - 6*f y) ∂ν) = 0) :
    (ν univ).toReal ≤ ∫ y, ((f y)^3)⁻¹ ∂ν := by
  have c : Continuous (fun y => 6 - 6 * f y) := by fun_prop
  have h1 := c.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact (μ:=ν)
  have h2 : Continuous (fun y => ((f y)^3)⁻¹) :=
    (hc.pow 3).inv₀ (fun y => pow_ne_zero _ (hp y).ne')
  have le := integral_mono ((integrable_const (1:ℝ)).add (h1.div_const 2))
    (h2.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    (fun y => tangent (f y) (hp y))
  simp only [Pi.add_apply] at le
  rw [integral_add (integrable_const (1:ℝ)) (h1.div_const 2), integral_div,he] at le
  simpa [Measure.real] using le

end Extremal
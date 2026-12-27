import Results.HVolumeDensity
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ENNReal Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)
    (e : Coord ≃L[ℝ] Domain)

set_option maxHeartbeats 400000
set_option synthInstance.maxSize 20000
theorem compose_log {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (g : ℝ × X → Y) (h : Measurable g) :
    Measurable (fun t : ℝ × X => g (Real.log t.1,t.2)) := by
  have hm : Measurable (fun t : ℝ × X => (Real.log t.1,t.2)) :=
    (Real.measurable_log.comp measurable_fst).prodMk measurable_snd
  exact h.comp hm

theorem scale_measurable (Φ : target v → ℝ) (b : Plane) :
    Measurable (fun t : ℝ × level Φ => radial b (Real.log t.1) t.2.val) :=
  compose_log _ (Section.to_cont b Φ).measurable
#print axioms scale_measurable

end PolarVolumes.Analytic.LinkIntegral

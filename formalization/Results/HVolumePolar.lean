import Results.HVolumeBorel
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

/-- Disintegration over positive radii with a measurable parametrization. -/
theorem radial_integral_of_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (k : ℝ × X → Y) (hk : Measurable k) (ν : Measure X) [SFinite ν]
    {B : Set Y} (hB : MeasurableSet B) :
    ((Transfer.radial.prod ν).restrict (Ioi 0 ×ˢ univ)).map k B =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^5) * ν (Prod.mk r ⁻¹' (k ⁻¹' B)) := by
  letI : SFinite Transfer.radial := by unfold Transfer.radial; infer_instance
  have ht := hB.preimage hk
  rw [Measure.map_apply hk hB,← Measure.prod_restrict,
    Measure.restrict_univ,Measure.prod_apply ht,Transfer.radial,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop)
      (measurable_measure_prodMk_left ht) measurableSet_Ioi]
  rfl

#print axioms radial_integral_of_map

end PolarVolumes.Analytic.LinkIntegral

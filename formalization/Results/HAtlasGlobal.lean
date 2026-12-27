import Results.HAtlasLink
import Results.HAtlasCone
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral.Intrinsic
open Area Transverse Set Filter Patch Levi Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
open Levi.Kaehler

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q R : Patch v)


/-- Compatible metric and symplectic form on the actual tangent charts,
the Levi-Civita descent law, and their restriction to the embedded unit level. -/
def Geometry : Prop :=
  MetricGeometry c cov ∧ ConnectionGeometry c ∧ LevelGeometry c cov hp ∧
  ∀ (P : Patch v), ∀ t ∈ cylinder,
    let f := c.choose ∘ P.write
    RicciFlat f t ∧
    ∀ u w r : W,
    2 * normalizedMetric f t (Christoffel (matrix f) t u w) r =
      fderiv ℝ (fun s => normalizedMetric f s w r) t u +
      fderiv ℝ (fun s => normalizedMetric f s u r) t w -
      fderiv ℝ (fun s => normalizedMetric f s u w) t r

theorem globalGeometry : Geometry c cov hp := by
  refine ⟨metric_geometry c cov,connection_geometry c,level_geometry c cov hp,?_⟩
  intro P t h
  have hf : ContDiffAt ℝ 4 (c.choose ∘ P.write) t := (smooth_potential c P h).of_le (by simp)
  have hm : ∀ᶠ u in 𝓝 t, (matrix (c.choose ∘ P.write) u).PosDef :=
    (open_cylinder.eventually_mem h).mono fun _ hu => matrix_pos c P hu
  exact ⟨real_ricciFlat hf hm (c.choose_spec.2.2.2.2.2 P t h).2.2.2.2.2.2,
    koszul hf (matrix_pos c P h)⟩

#print axioms globalGeometry

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

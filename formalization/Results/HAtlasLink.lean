import Results.HAtlasDomain
import Results.HAtlasTrace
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



def LevelGeometry : Prop :=
  (∀ x : Section.level c.choose,
    ∃ (P : Patch v) (a : U) (t : Domain), x ∈ (LinkIntegral.chart c cov hp P a).source ∧
      point c cov hp P a modelEquiv t = x.val) ∧
  ∀ (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain) (x : Domain),
    let t := point c cov hp P a e x
    let L := liftChart c cov hp P a e
    let D := fderiv ℝ L x
    let E := levelLift c cov hp P a e x
    let K := induced (c.choose ∘ P.write) (eulerMap (P.velocities z))
    Function.Injective E ∧ LinearMap.range E = LinearMap.ker (coneDf c cov t).toLinearMap ∧
    (∀ u : Domain, plotDerivative cov (point c cov hp P a e) x u = E u) ∧
    (∀ u w : Domain, coneMetric c cov t (E u) (E w) = levelMetric c cov hp P a e x u w) ∧
    (∀ (Q : Patch v) (b : U) (g : Coord ≃L[ℝ] Domain), x ∈ valid c cov hp P Q a e b →
      ∀ u : Domain, let A := switch c cov hp P Q a e b g
      point c cov hp Q b g (A x) = t ∧
      levelLift c cov hp Q b g (A x) (fderiv ℝ A x u) = E u) ∧
    (∀ X Y : W → W, DifferentiableAt ℝ X (L x) → DifferentiableAt ℝ Y (L x) →
      (X ∘ L) =ᶠ[𝓝 x] Y ∘ L → ∀ u, K (D u) X (L x) = K (D u) Y (L x)) ∧
    (∀ u w : Domain,
      (∃! b, IsCoefficient c cov hp P a e x u w b) ∧
      ∀ b, IsCoefficient c cov hp P a e x u w b ↔
        D b = K (D u) (basisField c cov hp P a e w) (L x)) ∧
    (∀ y w : Domain,
      (∃! B, IsCurvatureOf c cov hp P a e x y w B) ∧
      (∀ B, IsCurvatureOf c cov hp P a e x y w B ↔ RealizesCurvature c cov hp P a e x y w B) ∧
      ∀ B, IsCurvatureOf c cov hp P a e x y w B →
        LinearMap.trace ℝ Domain B = 4 * coneMetric c cov t (E y) (E w))

theorem level_geometry : LevelGeometry c cov hp := by
  refine ⟨level_coverage c cov hp,?_⟩
  intro P a e x
  refine ⟨level_injective c cov hp P a e x,level_range c cov hp P a e x,
    level_derivative c cov hp P a e x,level_pull c cov hp P a e x,
    fun Q b g h => level_frame_change c cov hp P Q a e b g h,
    fun X Y hx hy he => intrinsic_induced c cov hp P a e x hx hy he,
    fun u w => ⟨coefficient_unique c cov hp P a e x u w,induced_coefficient c cov hp P a e x u w⟩,?_⟩
  intro y w
  obtain ⟨h,h'⟩ := traced_metric c cov hp P a e x y w
  exact ⟨h,trace_identification c cov hp P a e x y w,h'⟩

#print axioms level_geometry

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

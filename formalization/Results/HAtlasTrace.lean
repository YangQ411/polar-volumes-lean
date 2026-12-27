import Results.HAtlasCoefficient
import Results.HAtlasGluing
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


variable (a : U) (e : Coord ≃L[ℝ] Domain)

/-- The same projected covariant derivative that produces the level Koszul
coefficients is used twice to form the curvature. -/
def IsCurvatureOf (x y w : Domain) (B : Domain →ₗ[ℝ] Domain) : Prop :=
  let L := liftChart c cov hp P a e
  let D := fderiv ℝ L x
  let q := L x
  let f := c.choose ∘ P.write
  let A := eulerMap (P.velocities z)
  let nabla := fieldDerivative f A
  let basis := basisField c cov hp P a e
  ∀ u : Domain, D (B u) =
    nabla (basis u) (nabla (basis y) (basis w)) q -
    nabla (basis y) (nabla (basis u) (basis w)) q -
    nabla (comm (basis u) (basis y)) (basis w) q

theorem basis_tangent (x v : Domain) : TangentAlong (c.choose ∘ P.write)
    (liftChart c cov hp P a e) x (basisField c cov hp P a e v) := by
  apply Eventually.of_forall
  intro t
  rw [basis_eq]
  exact (le_of_eq (lift_tangent c cov hp P a e t))
    (LinearMap.mem_range_self (fderiv ℝ (liftChart c cov hp P a e) t).toLinearMap v)

theorem trace_identification (x y w : Domain) (B : Domain →ₗ[ℝ] Domain) :
    IsCurvatureOf c cov hp P a e x y w B ↔ RealizesCurvature c cov hp P a e x y w B := by
  have h (C : Domain →ₗ[ℝ] Domain) (hC : RealizesCurvature c cov hp P a e x y w C) :
      IsCurvatureOf c cov hp P a e x y w C := by
    intro u
    exact hC u _ _ _ (basis_eq c cov hp P a e x u) (basis_eq c cov hp P a e x y)
      (basis_eq c cov hp P a e x w)
      ((basis_smooth c cov hp P a e x _).differentiableAt (by simp))
      ((basis_smooth c cov hp P a e x _).differentiableAt (by simp))
      ((basis_smooth c cov hp P a e x _).of_le (by simp))
      (basis_tangent c cov hp P a e x w)
  refine ⟨fun hB => ?_,h B⟩
  obtain ⟨C,hC,_⟩ := (coordinate_einstein c cov hp P a e x y w).1
  have hb : B = C := LinearMap.ext fun u =>
    lift_injective c cov hp P a e x ((hB u).trans (h C hC u).symm)
  exact hb.symm ▸ hC

theorem traced_metric (x y w : Domain) :
    (∃! B, IsCurvatureOf c cov hp P a e x y w B) ∧
    ∀ B, IsCurvatureOf c cov hp P a e x y w B →
      LinearMap.trace ℝ Domain B =
        4 * coneMetric c cov (point c cov hp P a e x) (levelLift c cov hp P a e x y)
          (levelLift c cov hp P a e x w) := by
  simp only [trace_identification,level_pull]
  exact coordinate_einstein c cov hp P a e x y w

#print axioms traced_metric

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

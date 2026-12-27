import Results.HAtlasMetric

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

def point (x : Domain) := ((LinkIntegral.chart c cov hp P a).symm (e.symm x)).val

theorem point_source (x : Domain) : point c cov hp P a e x ∈ P.source :=
  Section.writeLevel_source P (Section.potential_data cov c) _

def levelLift (x : Domain) : Domain →ₗ[ℝ] W :=
  ((frame cov P _ (point_source c cov hp P a e x)).restrictScalars ℝ).toLinearMap.comp
    (fderiv ℝ (liftChart c cov hp P a e) x).toLinearMap

theorem level_pull (x u w : Domain) :
    coneMetric c cov (point c cov hp P a e x) (levelLift c cov hp P a e x u)
      (levelLift c cov hp P a e x w) = levelMetric c cov hp P a e x u w :=
  (metric_pull c cov P (point_source c cov hp P a e x)
    (fderiv ℝ (liftChart c cov hp P a e) x u) (fderiv ℝ (liftChart c cov hp P a e) x w)).1

theorem level_range (x : Domain) :
    LinearMap.range (levelLift c cov hp P a e x) =
      LinearMap.ker (coneDf c cov (point c cov hp P a e x)).toLinearMap := by
  let t := point c cov hp P a e x
  have ht := point_source c cov hp P a e x
  let E := frame cov P t ht
  let D := fderiv ℝ (liftChart c cov hp P a e) x
  have h (v : W) : coneDf c cov t (E v) = fderiv ℝ (c.choose ∘ P.write) (liftChart c cov hp P a e x) v :=
    (metric_pull c cov P ht v v).2.2
  ext y
  rw [LinearMap.mem_ker]
  change (∃ u, E (D u) = y) ↔ coneDf c cov t y = 0
  constructor
  · rintro ⟨u,rfl⟩
    rw [h]
    exact (le_of_eq (lift_tangent c cov hp P a e x)) (LinearMap.mem_range_self D.toLinearMap u)
  · intro hy
    have hv : E.symm y ∈ Kaehler.tangent (c.choose ∘ P.write) (liftChart c cov hp P a e x) := by
      change fderiv ℝ _ _ _ = 0
      rwa [← h,E.apply_symm_apply]
    obtain ⟨u,hu⟩ := (le_of_eq (lift_tangent c cov hp P a e x).symm) hv
    exact ⟨u,(congrArg E hu).trans (E.apply_symm_apply y)⟩

theorem level_injective (x : Domain) : Function.Injective (levelLift c cov hp P a e x) :=
  (frame cov P _ (point_source c cov hp P a e x)).injective.comp
    (lift_injective c cov hp P a e x)

#print axioms level_pull
#print axioms level_range

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

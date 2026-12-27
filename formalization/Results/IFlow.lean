import Results.HGlobalWitness
import Results.GeneralRank

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Patch Levi Moment Dynamics
open PentagonToric (Vec)
open scoped Real Matrix Classical
open Flow Comparison Transfer

set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 440000

/-- The height-last infinitesimal vector is in radians. The circle coordinates
of the linear flow are in turns. -/
theorem radians_flow (b : Space) (s : ℝ) :
    radians (s • b) = flow b (turns s) := by
  ext i
  simp [radians,flow,turns]
  ring_nf

theorem turns_onto : Function.Surjective turns := by
  intro t
  refine ⟨t * (2 * π), ?_⟩
  unfold turns
  field_simp

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))

theorem orbit_flow (s : ℝ) :
    orbit c.choose c.choose_spec.2.1 z s =
      action c.choose c.choose_spec.2.1 (flow (direction z) (turns s)) := by
  rw [orbit_radians c,radians_flow]

/-- Equality in the space of transformations, with both directions of time rescaling. -/
theorem orbit_range :
    range (orbit c.choose c.choose_spec.2.1 z) =
      action c.choose c.choose_spec.2.1 '' range (flow (direction z)) := by
  ext g
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,⟨turns s,rfl⟩,(orbit_flow c s).symm⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    obtain ⟨s,rfl⟩ := turns_onto t
    exact ⟨s,orbit_flow c s⟩

/-- Equality on the link. This does not require the point to be free. -/
theorem orbit_point_range (l : UnitLevel c.choose) :
    range (fun s => orbit c.choose c.choose_spec.2.1 z s l) =
      (fun t => action c.choose c.choose_spec.2.1 t l) '' range (flow (direction z)) := by
  change range ((fun g : C(UnitLevel c.choose,UnitLevel c.choose) => g l) ∘
    orbit c.choose c.choose_spec.2.1 z) = _
  rw [range_comp,orbit_range c,image_image]

/-- Effective transformations preserve the entire rank torus. -/
theorem orbit_rank (h : ContactTorus c cov hp) :
    Nonempty (UnitAddTorus (Fin (GeneralRank.rankQ (direction z))) ≃ₜ
      ↥(closure (range (orbit c.choose c.choose_spec.2.1 z)))) := by
  rw [orbit_range c, ← range_comp]
  exact GeneralRank.realized_rank (direction z) _ (action c.choose c.choose_spec.2.1).continuous
    h.1.injective

/-- Evaluating at a point also preserves this rank if the point has trivial stabilizer. -/
theorem orbit_point_rank (l : UnitLevel c.choose)
    (hi : Function.Injective (fun t => action c.choose c.choose_spec.2.1 t l)) :
    Nonempty (UnitAddTorus (Fin (GeneralRank.rankQ (direction z))) ≃ₜ
      ↥(closure (range (fun s => orbit c.choose c.choose_spec.2.1 z s l)))) := by
  rw [orbit_point_range c, ← range_comp]
  exact GeneralRank.realized_rank (direction z) _
    ((action c.choose c.choose_spec.2.1).continuous.eval_const l) hi

end PolarVolumes.Analytic.LinkIntegral

import Results.HAtlasProject
import Results.HAtlasAlong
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


theorem induced_change {t : W} (h : t ∈ P.overlap Q) {X Y : W → W}
    (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y (P.transition Q t))
    (hxy : Related P Q t X Y) (u : W) :
    let A := P.transition Q
    let D := fderiv ℝ A t
    induced (c.choose ∘ Q.write) (eulerMap (Q.velocities z)) (D u) Y (A t) =
      D (induced (c.choose ∘ P.write) (eulerMap (P.velocities z)) u X t) := by
  dsimp only
  rw [induced,induced,along_change c P Q h hx hy hxy,project_change c P Q h]

/-- Restrictions of ambient fields give a well-defined connection on the level. -/
theorem intrinsic_induced (a : U) (e : Coord ≃L[ℝ] Domain) (x : Domain)
    {X Y : W → W} (hx : DifferentiableAt ℝ X (liftChart c cov hp P a e x))
    (hy : DifferentiableAt ℝ Y (liftChart c cov hp P a e x))
    (h : (X ∘ liftChart c cov hp P a e) =ᶠ[𝓝 x] Y ∘ liftChart c cov hp P a e) (u : Domain) :
    let L := liftChart c cov hp P a e
    let K := induced (c.choose ∘ P.write) (eulerMap (P.velocities z)) (fderiv ℝ L x u)
    K X (L x) = K Y (L x) := by
  intro L K
  have d := h.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x hx (lift_diff c cov hp P a e x),
    fderiv_comp x hy (lift_diff c cov hp P a e x)] at d
  have h' : X (L x) = Y (L x) := h.self_of_nhds
  have d' : fderiv ℝ X (L x) (fderiv ℝ L x u) =
    fderiv ℝ Y (L x) (fderiv ℝ L x u) := DFunLike.congr_fun d u
  unfold K induced along
  rw [h',d']

#print axioms induced_change
#print axioms intrinsic_induced

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

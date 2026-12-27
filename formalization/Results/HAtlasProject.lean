import Results.HAtlasChange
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


theorem radial_pair {t : W} (h : t ∈ cylinder) (u : W) :
    normalizedMetric (c.choose ∘ P.write) t (eulerMap (P.velocities z) t) u =
    fderiv ℝ (c.choose ∘ P.write) t u :=
  (P.chart_radial_metric z _ (fun _ h => smooth_potential c P h)
    c.choose_spec.2.2.1 c.choose_spec.2.1 _ h).1 u

include c in
theorem radial_change {t : W} (h : t ∈ P.overlap Q) :
    fderiv ℝ (P.transition Q) t (eulerMap (P.velocities z) t) =
      eulerMap (Q.velocities z) (P.transition Q t) := by
  let A := P.transition Q
  let g := c.choose ∘ Q.write
  let D := fderiv ℝ A t
  let B := eulerMap (P.velocities z) t
  let C := eulerMap (Q.velocities z) (A t)
  have hq := P.in_target Q h
  have hh (w : W) : normalizedMetric g (A t) (D B) w = normalizedMetric g (A t) C w := by
    obtain ⟨x,rfl⟩ := transition_onto P Q h w
    exact (transition_metric c P Q h B x).trans ((radial_pair c P h.1 x).trans
      ((cross_df c P Q h x).symm.trans ((by rw [real_transition P Q h]; rfl :
        fderiv ℝ g (A t) (fderiv ℂ A t x) = fderiv ℝ g (A t) (fderiv ℝ (P.transition Q) t x)).trans
        (radial_pair c Q hq _).symm)))
  change D B = C
  by_contra hn
  have hm := (normalized_positive ((smooth_potential c Q hq).of_le (by simp)) (matrix_pos c Q hq)
    _ (sub_ne_zero.mpr hn)).1
  rw [map_sub (normalizedMetric g _),sub_apply,hh,sub_self] at hm
  exact lt_irrefl _ hm

theorem project_change {t : W} (h : t ∈ P.overlap Q) (w : W) :
    fderiv ℝ (P.transition Q) t (proj (c.choose ∘ P.write) (eulerMap (P.velocities z)) t w) =
      proj (c.choose ∘ Q.write) (eulerMap (Q.velocities z)) (P.transition Q t)
        (fderiv ℝ (P.transition Q) t w) := by
  have h₁ := (P.potential_transfer Q c.choose h).self_of_nhds
  rw [proj,proj,map_sub,map_smul,radial_change c P Q h]
  unfold rat
  rw [real_transition P Q h,h₁]
  change _ = fderiv ℂ (P.transition Q) t w - (fderiv ℝ _ _ (fderiv ℂ (P.transition Q) t w) / _) • _
  rw [cross_df c P Q h]
  rfl

#print axioms project_change

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

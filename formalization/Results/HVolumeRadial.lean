import Results.HVolumePolar
import Results.HVolumeGram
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

def radialParam (x : ℝ × level c.choose) : target v :=
  radial z (Real.log x.1) x.2.val

def radiusOf (y : target v) := Real.exp (Section.time c.choose y)

theorem radialParam_measurable : Measurable (radialParam c) :=
  scale_measurable c.choose z

include cov in
theorem radiusOf_measurable : Measurable (radiusOf c) :=
  (Section.time_cont (Section.potential_data cov c)).rexp.measurable

include cov in
theorem radialParam_inverse {r : ℝ} (hr : 0 < r) (u : level c.choose) :
    radiusOf c (radialParam c (r,u)) = r ∧
    project (Section.potential_data cov c) (radialParam c (r,u)) = u := by
  let d := Section.potential_data cov c
  constructor
  · change Real.exp (Section.time (Section.potential c) (radial z (Real.log r) u.val)) = r
    rw [Section.time_radial d]
    change Real.exp (Real.log r + Section.time c.choose u.val) = r
    rw [Section.time_level u,add_zero,Real.exp_log hr]
  exact (Section.project_radial d _ _).trans (Section.project_level d u)

variable (ν : Measure (level c.choose))

def coneMeasure : Measure (target v) :=
  ((Transfer.radial.prod ν).restrict (Ioi 0 ×ˢ univ)).map (radialParam c)

variable [SFinite ν]

include cov in
theorem coneMeasure_mass :
    6 * (coneMeasure c ν (Transfer.ball (radiusOf c))).toReal = (ν univ).toReal :=
  Transfer.radial_integration _ ν _ (radiusOf_measurable c cov) _ (radialParam_measurable c)
    (fun _ hr u => (radialParam_inverse c cov hr u).1) rfl

def levelFiber (B : Set (target v)) (r : ℝ) : Set (level c.choose) :=
  Prod.mk r ⁻¹' (radialParam c ⁻¹' B)

theorem coneMeasure_apply {B : Set (target v)} (hB : MeasurableSet B) :
    coneMeasure c ν B = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^5) * ν (levelFiber c B r) := by
  exact radial_integral_of_map _ (radialParam_measurable c) ν hB

theorem coneMeasure_chart (hν : RiemannianMeasure c cov hp ν)
    {B : Set (target v)} (hB : MeasurableSet B)
    (h : B ⊆ project (Section.potential_data cov c) ⁻¹' (chart c cov hp P a).source) :
    coneMeasure c ν B = ∫⁻ r in Ioi (0:ℝ),
      ∫⁻ x in e '' (chart c cov hp P a '' levelFiber c B r),
        ENNReal.ofReal (Real.sqrt (radialGram c cov hp P a e r x).det) := by
  rw [coneMeasure_apply c ν hB]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hF : MeasurableSet (levelFiber c B r) :=
    (hB.preimage (radialParam_measurable c)).preimage measurable_prodMk_left
  have hsub : levelFiber c B r ⊆ (chart c cov hp P a).source := by
    intro u hu
    have hy := h (show radialParam c (r,u) ∈ B from hu)
    change project (Section.potential_data cov c) (radialParam c (r,u)) ∈ (chart c cov hp P a).source at hy
    rwa [(radialParam_inverse c cov hr u).2] at hy
  have hℓ := (levelWeight_smooth c cov hp P a e).continuous.measurable.ennreal_ofReal
  dsimp only
  rw [riemannian_isLevelVolume c cov hp hν P a e _ hF hsub,← lintegral_const_mul _ hℓ]
  simp_rw [radialGram_density c cov hp P a e (show 0 < r from hr),
    ENNReal.ofReal_mul (show 0 ≤ r^5 from pow_nonneg (le_of_lt hr) _)]

#print axioms coneMeasure_chart
#print axioms coneMeasure_mass

end PolarVolumes.Analytic.LinkIntegral

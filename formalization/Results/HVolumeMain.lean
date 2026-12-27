import Results.HVolumeIntrinsic
import Results.HVolumeRadial
import Results.HRadius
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

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 20000

/-- The metric of the punctured cone pulled back through the entire
positive radius chart, evaluated on the real product frame. -/
def positiveGram (r : ℝ) (x : Domain) :
    Matrix (Fin 1 ⊕ Index) (Fin 1 ⊕ Index) ℝ :=
  let L := radiusLift c cov hp P a e
  let h := normalizedMetric (c.choose ∘ P.write) (L (r,x))
  let J := fderiv ℝ L (r,x)
  Matrix.of fun i j => h (J (radialFrame i)) (J (radialFrame j))

theorem positiveGram_eq {r : ℝ} (hr : 0 < r) (x : Domain) :
    positiveGram c cov hp P a e r x = radialGram c cov hp P a e r x := by
  ext i j
  exact (radius_splitting c cov hp P a e r hr x (radialFrame i).2 (radialFrame j).2
    (radialFrame i).1 (radialFrame j).1).trans
    (radialMetric_eq c cov hp P a e hr x (radialFrame i) (radialFrame j)).symm

theorem positiveGram_density {r : ℝ} (hr : 0 < r) (x : Domain) :
    Real.sqrt (positiveGram c cov hp P a e r x).det =
      r^5 * Real.sqrt (intrinsicGram c cov hp P a e id x).det := by
  rw [positiveGram_eq c cov hp P a e hr,radialGram_density c cov hp P a e hr,
    intrinsicGram_eq,reparam_id,levelWeight_eq]

variable (ν : Measure (level c.choose))

theorem positiveVolume_chart [SFinite ν] (hν : RiemannianMeasure c cov hp ν)
    {B : Set (target v)} (hB : MeasurableSet B)
    (h : B ⊆ project (Section.potential_data cov c) ⁻¹' (chart c cov hp P a).source) :
    coneMeasure c ν B = ∫⁻ r in Ioi (0:ℝ),
      ∫⁻ x in e '' (chart c cov hp P a '' levelFiber c B r),
        ENNReal.ofReal (Real.sqrt (positiveGram c cov hp P a e r x).det) := by
  rw [coneMeasure_chart c cov hp P a e ν hν hB h]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  simp_rw [positiveGram_eq c cov hp P a e (show 0 < r from hr)]

/-- The same volume in every intrinsic level chart and the compatible positive
radius charts on the cone, including the omitted toric strata. -/
def MetricVolumeLaw : Prop :=
  (inferInstance : MeasurableSpace (level c.choose)) = borel (level c.choose) ∧
  RiemannianMeasure c cov hp ν ∧ IsFiniteMeasure ν ∧
  ChartDensity (Section.potential_data cov c) hp ν ∧
  ν (omitted c.choose) = 0 ∧
  (∀ x, (radiusOf c x)^2 = 2 * c.choose x) ∧
  (6 * (coneMeasure c ν (Transfer.ball (radiusOf c))).toReal = (ν univ).toReal) ∧
  ∀ (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain),
    (∀ x, (intrinsicGram c cov hp P a e id x).PosDef) ∧
    (∀ Q b g x, x ∈ valid c cov hp P Q a e b →
      let A := switch c cov hp P Q a e b g
      Real.sqrt (intrinsicGram c cov hp P a e id x).det =
        |(fderiv ℝ A x).det| * Real.sqrt (intrinsicGram c cov hp Q b g id (A x)).det) ∧
    (∀ (B : Set (level c.choose)), MeasurableSet B → B ⊆ (chart c cov hp P a).source →
      ∀ (A : Domain → Domain) (V : Set Domain), MeasurableSet V → InjOn A V →
        (∀ x ∈ V, DifferentiableAt ℝ A x) → A '' V = e '' (chart c cov hp P a '' B) →
        ν B = ∫⁻ x in V, ENNReal.ofReal (Real.sqrt (intrinsicGram c cov hp P a e A x).det)) ∧
    (∀ r > 0, ∀ x, Real.sqrt (positiveGram c cov hp P a e r x).det =
      r^5 * Real.sqrt (intrinsicGram c cov hp P a e id x).det) ∧
    (∀ B : Set (target v), MeasurableSet B →
      B ⊆ project (Section.potential_data cov c) ⁻¹' (chart c cov hp P a).source →
      coneMeasure c ν B = ∫⁻ r in Ioi (0:ℝ),
        ∫⁻ x in e '' (chart c cov hp P a '' levelFiber c B r),
          ENNReal.ofReal (Real.sqrt (positiveGram c cov hp P a e r x).det))

variable (F : Fan ι) {r n : ℕ}

theorem full_metric_volume (hs : EinsteinSection c cov hp F r n)
    (μ : Measure (level c.choose)) (hμ : RiemannianMeasure c cov hp μ) :
    MetricVolumeLaw c cov hp μ := by
  obtain ⟨hfin,hd,ho,_⟩ := hs.1.2.2 μ (riemannian_isLevelVolume c cov hp hμ)
  let : IsFiniteMeasure μ := hfin
  refine ⟨borelLevel c,hμ,hfin,hd,ho,positive_radius (Section.potential_data cov c),
    coneMeasure_mass c cov μ,?_⟩
  intro Q b g
  exact ⟨intrinsicGram_pos c cov hp Q b g,
    fun R a e _ hx => intrinsic_overlap c cov hp Q R b g a e hx,
    (intrinsic_volume_iff c cov hp μ).mp hμ Q b g,
    fun _ hr => positiveGram_density c cov hp Q b g hr,
    fun _ hB h => positiveVolume_chart c cov hp Q b g μ hμ hB h⟩

theorem metric_mass [Nonempty ι] (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) (hs : EinsteinSection c cov hp F r n)
    (μ : Measure (level c.choose)) (hμ : RiemannianMeasure c cov hp μ) :
    6 * (coneMeasure c μ (Transfer.ball (radiusOf c))).toReal = (μ univ).toReal ∧
    (μ univ).toReal = 6 * ((Solution.normalized.prod volume) (logCut z S.potential ×ˢ angles)).toReal := by
  obtain ⟨hfin,_,_,he,_⟩ := hs.1.2.2 μ (riemannian_isLevelVolume c cov hp hμ)
  let : IsFiniteMeasure μ := hfin
  refine ⟨coneMeasure_mass c cov μ,?_⟩
  exact (div_left_inj₀ (show π^3 ≠ 0 by positivity)).mp
    (he.trans (Solution.normalized_ratio v F hv z hz S).symm)

#print axioms metric_mass
#print axioms full_metric_volume

end PolarVolumes.Analytic.LinkIntegral

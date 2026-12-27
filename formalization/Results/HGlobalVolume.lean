import Results.HVolumeMain
import Results.HTrial
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



open Comparison Truncation
open scoped IntermediateField
local instance : Fact (0 < 2*π) := ⟨by positivity⟩
variable [Nonempty ι] (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    {r n : ℕ} {o : Set Flow.T₃}

theorem cone_axes_null (ν : Measure (level c.choose)) [SFinite ν]
    (ho : ν (omitted c.choose) = 0) : coneMeasure c ν (Transfer.regularOrbit v)ᶜ = 0 := by
  have hb : MeasurableSet (Transfer.regularOrbit v) := by
    unfold Transfer.regularOrbit
    rw [setOf_forall]
    exact MeasurableSet.iInter fun m =>
      (isOpen_ne_fun ((continuous_apply m).comp continuous_subtype_val) continuous_const).measurableSet
  rw [coneMeasure_apply c ν hb.compl]
  have hs (r : ℝ) : levelFiber c (Transfer.regularOrbit v)ᶜ r ⊆ omitted c.choose := by
    intro l h hr
    apply h
    intro m
    exact mul_ne_zero (χ_ne (uniformize_torus _) _) (hr m)
  simp only [fun r => measure_mono_null (hs r) ho,mul_zero,lintegral_zero]

def MetricRatio (ν : Measure (level c.choose)) :=
  (ν univ).toReal / (volume : Measure Spherical.E).toSphere.real univ

def ExactVolume (degree : ℕ) (ν : Measure (level c.choose)) : Prop :=
  MetricVolumeLaw c cov hp ν ∧ IsLevelVolume c cov hp ν ∧
  coneMeasure c ν (Transfer.regularOrbit v)ᶜ = 0 ∧
  (volume : Measure Spherical.E).toSphere.real univ = π^3 ∧
  (volume : Measure Spherical.Angle).real univ = (2*π)^3 ∧
  (ν univ).toReal = 6 * ((Solution.normalized.prod volume) (logCut z S.potential ×ˢ angles)).toReal ∧
  (ν univ).toReal = trialVolume z S.potential (direction z) ∧
  (ν univ).toReal = 6 * (2*π)^3 * (volume (metricCut F z)).toReal ∧
  6 * (volume (trunc F z 1)).toReal = 2 * F.polarArea z ∧
  MetricRatio c ν = 2 * F.polarArea z / 27 ∧
  ℚ⟮Comparison.unit F z⟯ = ℚ⟮F.polarArea z⟯ ∧
  ℚ⟮MetricRatio c ν⟯ = ℚ⟮F.polarArea z⟯ ∧
  IsIntegral ℚ (MetricRatio c ν) ∧ Module.finrank ℚ ℚ⟮MetricRatio c ν⟯ = degree

include hv in
theorem exact_volume (hs : EinsteinSection c cov hp F r n)
    (h : Comparison.Statement F z r n o)
    (ν : Measure (level c.choose)) (hν : RiemannianMeasure c cov hp ν) :
    ExactVolume c cov hp F n ν := by
  obtain ⟨hz,_,_,hu,hr,huf,hrf,hint,hdeg,_⟩ := h
  have hi := riemannian_isLevelVolume c cov hp hν
  obtain ⟨hf,_,ho,hv',_⟩ := hs.1.2.2 ν hi
  letI : IsFiniteMeasure ν := hf
  have ha : MetricRatio c ν = 2 * F.polarArea z / 27 := by
    rw [MetricRatio,Spherical.sphere_measure,hv']
  have hcut : (ν univ).toReal = 6 * (2*π)^3 * (volume (metricCut F z)).toReal :=
    (div_left_inj₀ (show π^3 ≠ 0 by positivity)).mp (hv'.trans hr.symm)
  refine ⟨full_metric_volume c cov hp F hs ν hν,hi,cone_axes_null c ν ho,
    Spherical.sphere_measure,Spherical.angle_measure,
    (metric_mass c cov hp F hv hz hs ν hν).2,?_,hcut,hu,ha,huf,?_⟩
  · rw [trial_mass F hv hz,ReebSlice.cut_eq F v hv,hcut]
  rw [ha,← hr]
  exact ⟨hrf,hint,hdeg⟩
end PolarVolumes.Analytic.LinkIntegral

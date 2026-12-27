import Results.PlusPaths
import Results.IRank
import Results.HGlobalWitness
/-! Intrinsic realization independent of a degree prediction. This module
specializes the geometric arguments in MeasuredLink, HGlobalCone, HVolumeMain,
HGlobalVolume and HGlobalReeb to their actual geometric premises. -/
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



open TopologicalSpace


open scoped IntermediateField
open Comparison Truncation
variable [Nonempty ι] (F : Fan ι)
def Neutral : Prop :=
  Section.SmoothLevel (Section.potential_data cov c) hp cov ∧
  EinsteinAtlas c cov hp ∧
  (∃! ν : Measure (level c.choose), IsLevelVolume c cov hp ν) ∧
  ∀ ν : Measure (level c.choose), IsLevelVolume c cov hp ν →
    IsFiniteMeasure ν ∧ ChartDensity (Section.potential_data cov c) hp ν ∧
    ν (omitted c.choose) = 0 ∧ (ν univ).toReal / π^3 = 2 * F.polarArea z / 27

include P in
theorem neutral (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) (fg : AddMonoid.FG (Toric.lattice v)) :
    Neutral c cov hp F := by
  have hu := unique_level_volume c cov hp P fg
  refine ⟨Section.from_chart hp cov fg c,einstein_atlas _ _ _,hu,?_⟩
  intro ν hν
  have eq := hu.unique hν (volume_local c cov hp P)
  subst ν
  obtain ⟨hfin,_,hr⟩ := levelMeasure_mass c P F hv hz
  have hd := level_chart_density c cov hp P
  have hn := Section.omitted_level_null (Section.potential_data cov c) hp cov fg
    (levelMeasure c P) hd
  exact ⟨hfin,hd,hn,hr⟩

theorem neutral_unique (hs : Neutral c cov hp F) :
    ∃! ν, RiemannianMeasure c cov hp ν := by
  obtain ⟨μ,hμ,hu⟩ := hs.2.2.1
  exact ⟨μ,riemannian_of_level c cov hp hμ,fun _ h => hu _ (riemannian_isLevelVolume c cov hp h)⟩

section
variable [ChartedSpace Coord (Reduction.Link v)]
  [ChartedSpace M (Reduction.Punctured v)] (σ : Reduction.Splitting v)
theorem neutral_cone (hs : Neutral c cov hp F)
    (sc : SmoothCone v) (h : EquivariantBridge σ) (nxt : ι → ι)
    (hn : range (face (v:=v)) = labels nxt)
    (hb : letI := analyticSpace cov
          ∃ E : Diffeomorph 𝓘(ℝ,M) 𝓘(ℝ,W) (Reduction.Punctured v) (target v) ∞,
            ∀ x : Reduction.coneShell v, (E (mk x)).val = mono v x.val) :
    SasakiEinstein c cov hp σ nxt := by
  letI := analyticSpace cov
  obtain ⟨E,hE⟩ := hb
  letI : PathConnectedSpace (Reduction.Link v) := sc.2.2.2.1
  letI : PathConnectedSpace Reduction.Radius := logParameter.symm.pathConnectedSpace
  letI : PathConnectedSpace (Reduction.Punctured v) :=
    (Reduction.radialProduct v).symm.pathConnectedSpace
  letI : PathConnectedSpace (target v) := E.toHomeomorph.pathConnectedSpace
  letI : SecondCountableTopology (Reduction.Punctured v) := sc.2.2.2.2.2.2.2.2.1
  letI : SecondCountableTopology (target v) := E.toHomeomorph.symm.secondCountableTopology
  let d := Section.potential_data cov c
  have surj : Function.Surjective (project d) := fun l => ⟨l.val,Section.project_level d l⟩
  letI : PathConnectedSpace (level c.choose) := surj.pathConnectedSpace (Section.project_cont d)
  refine ⟨sc,⟨E,hE,intertwines σ E.toHomeomorph hE⟩,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    (level_faces c cov).trans hn,complex_geometry c cov hp,
    Intrinsic.globalGeometry c cov hp,hs.2.1,?_,contact_torus c cov hp h⟩
  exact ⟨hs.1,Real.contDiff_exp,fun _ hr => Real.contDiffAt_log.mpr hr.ne',
    positive_radius d,fun Q b g => ⟨radius_identity c cov hp Q b g,radius_splitting c cov hp Q b g⟩⟩


end

open scoped ENNReal
theorem neutral_metric (hs : Neutral c cov hp F)
    (μ : Measure (level c.choose)) (hμ : RiemannianMeasure c cov hp μ) :
    MetricVolumeLaw c cov hp μ := by
  obtain ⟨hfin,hd,ho,_⟩ := hs.2.2.2 μ (riemannian_isLevelVolume c cov hp hμ)
  let : IsFiniteMeasure μ := hfin
  refine ⟨borelLevel c,hμ,hfin,hd,ho,positive_radius (Section.potential_data cov c),
    coneMeasure_mass c cov μ,?_⟩
  intro Q b g
  exact ⟨intrinsicGram_pos c cov hp Q b g,
    fun R a e _ hx => intrinsic_overlap c cov hp Q R b g a e hx,
    (intrinsic_volume_iff c cov hp μ).mp hμ Q b g,
    fun _ hr => positiveGram_density c cov hp Q b g hr,
    fun _ hB h => positiveVolume_chart c cov hp Q b g μ hμ hB h⟩


variable (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
include hv in
theorem neutral_volume (hz : z ∈ interior F.body) (hs : Neutral c cov hp F)
    {n : ℕ} (hi' : IsIntegral ℚ (2 * F.polarArea z / 27))
    (hd : Module.finrank ℚ ℚ⟮2 * F.polarArea z / 27⟯ = n)
    (ν : Measure (level c.choose)) (hν : RiemannianMeasure c cov hp ν) :
    ExactVolume c cov hp F n ν := by
  have hi := riemannian_isLevelVolume c cov hp hν
  obtain ⟨hf,_,ho,hv'⟩ := hs.2.2.2 ν hi
  letI : IsFiniteMeasure ν := hf
  have ha : MetricRatio c ν = 2 * F.polarArea z / 27 := by
    rw [MetricRatio,Spherical.sphere_measure,hv']
  have hcut : (ν univ).toReal = 6 * (2*π)^3 * (volume (metricCut F z)).toReal :=
    (div_left_inj₀ (show π^3 ≠ 0 by positivity)).mp (hv'.trans (metric_factor F z hz).symm)
  refine ⟨neutral_metric c cov hp F hs ν hν,hi,cone_axes_null c ν ho,
    Spherical.sphere_measure,Spherical.angle_measure,
    ?_,?_,hcut,unit_factor F z hz,ha,?_,?_⟩
  · exact (div_left_inj₀ (show π^3 ≠ 0 by positivity)).mp
      (hv'.trans (Solution.normalized_ratio v F hv z hz S).symm)
  · rw [trial_mass F hv hz,ReebSlice.cut_eq F v hv,hcut]
  · rw [show Comparison.unit F z = F.polarArea z * algebraMap ℚ ℝ 2 by
      unfold Comparison.unit; rw [unit_factor F z hz]; norm_num; ring]
    exact IntermediateField.adjoin_simple_mul_algebraMap _ _ (by norm_num)
  · rw [ha]
    refine ⟨?_,hi',hd⟩
    rw [show 2 * F.polarArea z / 27 = F.polarArea z * algebraMap ℚ ℝ (2/27) by
      norm_num; ring]
    exact IntermediateField.adjoin_simple_mul_algebraMap _ _ (by norm_num)

include hv in
theorem neutral_minimum (h : PolarMinimum F z) (hs : Neutral c cov hp F)
    {n : ℕ} (hi : IsIntegral ℚ (2 * F.polarArea z / 27))
    (hd : Module.finrank ℚ ℚ⟮2 * F.polarArea z / 27⟯ = n)
    (hc : ContactTorus c cov hp) : GeometricMinimum c cov hp := by
  have m : ReebSlice.Minimizes v (direction z) := by
    apply ReebSlice.unique_direction F v hv z h.1
    simp_rw [metric_eq]
    exact minimum_transfer F z h.1 (1/6) (by norm_num) h.2
  refine ⟨m,hc,neutral_unique c cov hp F hs,?_,?_⟩
  · intro μ hμ
    have H := neutral_volume c cov hp F hv h.1 hs hi hd μ hμ
    exact ⟨H.2.2.1,H.2.2.2.2.2.2.1⟩
  intro Q
  refine ⟨cone_coordinates Q,log_differential Q,log_density c Q,?_⟩
  intro b hb
  refine ⟨trial_derivative Q b,trial_moment c Q b,?_⟩
  intro θ
  rw [hamiltonian_mass,hamiltonian_mass]
  exact ⟨trial_mass F hv h.1 S b,trial_unique F hv h.1 S m b hb⟩

#print axioms neutral
#print axioms neutral_cone
#print axioms neutral_volume
#print axioms neutral_minimum
end PolarVolumes.Analytic.LinkIntegral

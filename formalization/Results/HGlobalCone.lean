import Results.HWorld
import Results.HRadius
import Results.HAtlasGlobal
import Results.HReebMain
import Results.HSeed
import Results.AnalyticChartBridge
import Results.Cone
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

def RadialStructure : Prop :=
  let d := Section.potential_data cov c
  Section.SmoothLevel d hp cov ∧
  ContDiff ℝ ∞ Real.exp ∧ (∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ Real.log r) ∧
  (∀ x, ((positiveProduct d).symm x).1.val ^ 2 = 2 * c.choose x) ∧
  ∀ (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain),
    (∀ r : Ioi (0:ℝ), ∀ x, P.write (radiusLift c cov hp P a e (r.val,x)) =
      positiveProduct d (r,(chart c cov hp P a).symm (e.symm x))) ∧
    ∀ r : ℝ, 0 < r → ∀ (x u w : Domain) (s t : ℝ),
    let L := radiusLift c cov hp P a e
    normalizedMetric (c.choose ∘ P.write) (L (r,x))
      (fderiv ℝ L (r,x) (s,u)) (fderiv ℝ L (r,x) (t,w)) =
      s*t + r^2 * levelMetric c cov hp P a e x u w

variable [ChartedSpace Coord (Reduction.Link v)]
  [ChartedSpace M (Reduction.Punctured v)] (σ : Reduction.Splitting v)

def SasakiEinstein (nxt : ι → ι) : Prop :=
  letI := analyticSpace cov
  SmoothCone v ∧
  (∃ E : Diffeomorph 𝓘(ℝ,M) 𝓘(ℝ,W) (Reduction.Punctured v) (target v) ∞,
    (∀ x : Reduction.coneShell v, (E (mk x)).val = mono v x.val) ∧
    ∀ t q, E (radialAct σ t q) = twist t (E q)) ∧
  T2Space (target v) ∧ SecondCountableTopology (target v) ∧ PathConnectedSpace (target v) ∧
  T2Space (level c.choose) ∧ SecondCountableTopology (level c.choose) ∧
  PathConnectedSpace (level c.choose) ∧ Nonempty (level c.choose) ∧
  levelFaces c = labels nxt ∧ ComplexGeometry c cov hp ∧
  Intrinsic.Geometry c cov hp ∧ EinsteinAtlas c cov hp ∧
  RadialStructure c cov hp ∧ ContactTorus c cov hp

theorem global_cone {F : Fan ι} {r n : ℕ} (hs : EinsteinSection c cov hp F r n)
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
    Intrinsic.globalGeometry c cov hp,hs.2,?_,contact_torus c cov hp h⟩
  exact ⟨hs.1.1.1,Real.contDiff_exp,fun _ hr => Real.contDiffAt_log.mpr hr.ne',
    positive_radius d,fun Q b g => ⟨radius_identity c cov hp Q b g,radius_splitting c cov hp Q b g⟩⟩

end PolarVolumes.Analytic.LinkIntegral

import Results.EinsteinSection
import Results.CanonicalVolume
import Results.AnalyticChartStrata
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)




def levelFaces (c : ChartConclusion v z S) := range (fun l : level c.choose => face l.val)

include cov in
theorem level_faces : levelFaces c = range (face (v:=v)) := by
  ext B
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  rintro ⟨x,rfl⟩
  let y := project (Section.potential_data cov c) x
  exact ⟨y,((classify cov x y.val).mp
    ⟨_,uniformize_torus (radialLog z (-Section.time c.choose x)),rfl⟩).symm⟩

theorem level_charts_cover (l : level c.choose) :
    ∃ (Q : Patch v) (b : U) (x : Domain), l ∈ (chart c cov hp Q b).source ∧
      (chart c cov hp Q b).symm (modelEquiv.symm x) = l ∧
      Q.write (liftChart c cov hp Q b modelEquiv x) = l.val := by
  obtain ⟨Q,hx⟩ := cov l.val
  let b := (Section.readLevel Q z l).2.2
  have hs : l ∈ (chart c cov hp Q b).source :=
    ⟨hx,mem_univ _,mem_univ _,Stereo.centered _⟩
  refine ⟨Q,b,modelEquiv (chart c cov hp Q b l),hs,?_,?_⟩
  · rw [modelEquiv.symm_apply_apply,(chart c cov hp Q b).left_inv hs]
  rw [lift_write,modelEquiv.symm_apply_apply,(chart c cov hp Q b).left_inv hs]

theorem real_flat (a : W) (ha : a ∈ cylinder) :
    Kaehler.RicciFlat (c.choose ∘ P.write) a := by
  have hc := c.choose_spec.2.2.2.2.2
  apply Kaehler.real_ricciFlat ((hc P a ha).1.of_le (by simp)) _ (hc P a ha).2.2.2.2.2.2
  filter_upwards [Patch.open_cylinder.eventually_mem ha] with x hx
  exact (hc P x hx).2.2.2.2.2.1

def ComplexGeometry : Prop :=
  letI := analyticSpace cov
  IsManifold 𝓘(ℂ,W) ω (target v) ∧ Module.finrank ℂ W = 3 ∧
  (∃ Ω : HolomorphicVolume v, ∀ Q : Patch v, Ω.localForm Q = canonical) ∧
  (∀ Q : Patch v, ∀ t ∈ torus, ∀ x : W,
    (canonical (Q.diagonal t x)).compContinuousLinearMap
      (fderiv ℂ (Q.diagonal t) x) = t 2 • canonical x) ∧
  (∀ Q : Patch v, ∀ x ∈ cylinder, let h := c.choose ∘ Q.write
    ContDiffAt ℝ ∞ h x ∧ extDeriv (normalizedOmega h) x = 0 ∧
    (∀ u w, normalizedOmega h x ![u,Complex.I • w] = normalizedMetric h x u w) ∧
    (∀ u : W, u ≠ 0 → 0 < normalizedMetric h x u u ∧
      0 < normalizedOmega h x ![u,Complex.I • u]) ∧
    Levi.density h x = 1 ∧ (matrix h x).PosDef ∧ Kaehler.RicciFlat h x) ∧
  (∀ l : level c.choose, ∃ (Q : Patch v) (b : U) (x : Domain), l ∈ (chart c cov hp Q b).source ∧
      (chart c cov hp Q b).symm (modelEquiv.symm x) = l ∧
      Q.write (liftChart c cov hp Q b modelEquiv x) = l.val) ∧
  levelFaces c = range (face (v:=v))

theorem complex_geometry : ComplexGeometry c cov hp := by
  refine ⟨analyticManifold cov,by simp [W],⟨atlasVolume cov,fun _ => rfl⟩,
    fun Q _ ht _ => Q.action_pullback ht,?_,level_charts_cover c cov hp,level_faces c cov⟩
  intro Q x hx
  obtain ⟨hs,hd,he,hp,hd',hm,_⟩ := c.choose_spec.2.2.2.2.2 Q x hx
  exact ⟨hs,hd,he,hp,hd',hm,real_flat c Q x hx⟩

#print axioms complex_geometry
end PolarVolumes.Analytic.LinkIntegral

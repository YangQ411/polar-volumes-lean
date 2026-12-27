import Geo.ForwardDomain
import Extremal.PartitionBase
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open scoped ENNReal Real Matrix ContDiff Classical
namespace Extremal
set_option maxHeartbeats 2400000
set_option maxRecDepth 2000
open Geo Geo.Transport Geo.Forward P3A Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped Topology Manifold
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

include h in
theorem law_chart (i : J) :
    Measure.map (Vol.chart D i) (ν.restrict (D i).source) =
      volume.withDensity (Fwd.density (g i)) := by
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  let _ := h.inhabited
  let E := Vol.chart D i
  have mE : MeasurableSet E.source := E.open_source.measurableSet
  rw [← Vol.source]
  ext S hs
  have mh : AEMeasurable E (ν.restrict E.source) := E.continuousOn.aemeasurable mE
  rw [Measure.map_apply_of_aemeasurable mh hs,Measure.restrict_apply' mE]
  · have hB : MeasurableSet (E ⁻¹' S ∩ E.source) := by
      let q : M → Domain := E.source.piecewise E (fun _ => 0)
      have mq : Measurable q := E.continuousOn.measurable_piecewise continuousOn_const mE
      have he : E ⁻¹' S ∩ E.source = q ⁻¹' S ∩ E.source := by
        ext x
        by_cases hx : x ∈ E.source <;> simp [q,hx]
      rw [he]
      exact (mq hs).inter mE
    have hS : E '' (E ⁻¹' S ∩ E.source) = S := by
      refine Subset.antisymm (image_subset_iff.mpr inter_subset_left) (fun x hx => ?_)
      have he : E.symm x ∈ E ⁻¹' S := show E (E.symm x) ∈ S by
        rw [E.right_inv (toTarget h i x)]; exact hx
      exact ⟨_,⟨he,E.map_target (toTarget h i x)⟩,E.right_inv (toTarget h i x)⟩
    rw [h.volume.patch i hB (by rw [← Vol.source];exact inter_subset_right),hS,withDensity_apply _ hs]


include h in
theorem integrate_chart (i : J) (A : M → ℝ) (hA : Continuous A)
    (Z : J → Domain → Domain) (hZ : Continuous (Z i))
    (φ : Domain → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y, localTerm D Z A i φ y ∂ν) = ∫ x, Vol.weight (g i) x *
      (φ x * A ((Vol.chart D i).symm x) + fderiv ℝ φ x (Z i x)) := by
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  let E := Vol.chart D i
  let f := fun x => φ x * A (E.symm x) + fderiv ℝ φ x (Z i x)
  have hc : Continuous E.symm := continuous_iff_continuousAt.mpr fun x =>
    E.symm.continuousAt (toTarget h i x)
  have m : Measurable (Fwd.density (g i)) := by
    have hg : Continuous (fun y => Matrix.of fun j l => g i y (frame j) (frame l)) :=
      continuous_pi fun j => continuous_pi fun l => (h.metric.2.2.1 _ _ _).continuous
    exact hg.matrix_det.sqrt.measurable.ennreal_ofReal
  have cf : Continuous f := (hφ.continuous.mul (hA.comp hc)).add
    ((hφ.continuous_fderiv (by simp)).clm_apply hZ)
  have e : localTerm D Z A i φ = E.source.indicator (f ∘ E) := by
    funext y
    by_cases hy : y ∈ E.source
    · rw [indicator_of_mem hy,Function.comp_apply]
      have hs : y ∈ (D i).source := by simpa [E] using hy
      simp only [localTerm,if_pos hs,f,E.left_inv hy]
      rfl
    · have hs : y ∉ (D i).source := by simpa [E] using hy
      rw [indicator_of_notMem hy,localTerm,if_neg hs]
  rw [e,integral_indicator E.open_source.measurableSet]
  have hm : AEMeasurable E (ν.restrict E.source) :=
    E.continuousOn.aemeasurable E.open_source.measurableSet
  change (∫ y in E.source, f (E y) ∂ν) = _
  rw [← integral_map hm cf.aestronglyMeasurable,show ν.restrict E.source =
      ν.restrict (D i).source by simp [E],law_chart h i,
    integral_withDensity_eq_integral_toReal_smul m (Filter.Eventually.of_forall
      (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (ENNReal.ofReal (Vol.weight (g i) x)).toReal • f x = _
  rw [ENNReal.toReal_ofReal (h.volume.positiveWeight i (toTarget h i x)).le]
  rfl
end Extremal
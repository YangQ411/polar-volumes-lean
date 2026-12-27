import Results.OperatorGraph
import Results.WeightedTransport
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse Gap
open scoped Topology ContDiff RealInnerProductSpace
variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B] {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
variable (P : Sublevel.AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
  (h₀ : ContDiff ℝ ∞ φ₀)

include P in
lemma path_interior : volume.restrict (interior K) = volume.restrict K := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
  exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
    (P.convex.addHaar_frontier volume)⟩

include P hφ in
lemma path_abs_det (x : Plane) : |(fderiv ℝ p x).det| = density (mix φ φ₀ t 0) x := by
  rw [← det_grad hφ P.grad P.smooth,path_det P hφ,abs_of_pos (density_pos _ _)]

include P hφ in
theorem path_integral (f : Plane → ℝ) :
    (∫ y in K, f y) = ∫ x, density (mix φ φ₀ t 0) x * f (p x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f:=p) (f':=fderiv ℝ p)
    volume MeasurableSet.univ (fun x _ => (P.smooth x).hasFDerivAt.hasFDerivWithinAt)
    P.injective.injOn f
  simpa only [image_univ,P.image,path_interior P,Measure.restrict_univ,smul_eq_mul,
    path_abs_det P hφ] using h

include P hφ in
theorem path_integrable (f : Plane → ℝ) :
    IntegrableOn f K ↔ Integrable (fun x => density (mix φ φ₀ t 0) x * f (p x)) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f:=p) (f':=fderiv ℝ p)
    volume MeasurableSet.univ (fun x _ => (P.smooth x).hasFDerivAt.hasFDerivWithinAt)
    P.injective.injOn f
  simpa only [IntegrableOn,image_univ,P.image,path_interior P,Measure.restrict_univ,
    smul_eq_mul,path_abs_det P hφ] using h

include P hφ h₀ in
theorem path_ae (f : Plane → Prop) :
    (∀ᵐ y ∂volume.restrict K, f y) ↔ (∀ᵐ x ∂(volume : Measure Plane), f (p x)) := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (f:=p) (f':=fderiv ℝ p)
    volume MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (P.smooth x).hasFDerivAt.hasFDerivWithinAt) P.injective.injOn
  simp only [image_univ,P.image,path_interior P,Measure.restrict_univ,path_abs_det P hφ] at h
  have he := P.smooth.continuous.measurableEmbedding P.injective
  rw [← h,he.ae_map_iff,ae_withDensity_iff
    (density_smooth (mix_smooth hφ h₀ t 0)).continuous.measurable.ennreal_ofReal]
  exact ⟨fun hf => hf.mono fun x hx => hx (ENNReal.ofReal_pos.mpr (density_pos _ _)).ne',
    fun hf => hf.mono fun _ hx _ => hx⟩

include P hφ h₀ in
theorem path_representative {f : Plane → ℝ} (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ∃ u : L K ℝ, ∀ᵐ x ∂(volume : Measure Plane), u (p x) = f x := by
  have he := P.smooth.continuous.measurableEmbedding P.injective
  let g := f ∘ he.invFun
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact P.compact.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hb
  have hg : MemLp g 2 (volume.restrict K) :=
    MemLp.of_bound (hf.measurable.comp he.measurable_invFun).aestronglyMeasurable C
      (Eventually.of_forall fun y => hC (he.invFun y))
  refine ⟨hg.toLp g,?_⟩
  filter_upwards [(path_ae P hφ h₀ fun y => (hg.toLp g) y = g y).mp hg.coeFn_toLp] with x hx
  rw [hx,show g (p x) = f x from congrArg f (he.leftInverse_invFun x)]

#print axioms path_integral
#print axioms path_integrable
#print axioms path_ae
#print axioms path_representative
end PolarVolumes.Linearization.Model
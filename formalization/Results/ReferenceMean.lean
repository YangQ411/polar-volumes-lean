import Results.GraphInverse
import Results.PathFirst
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse Input
open scoped Topology ContDiff RealInnerProductSpace
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane}

lemma measurable_jacobian (p : Plane → Plane) : Measurable (jacobian p) :=
  ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ p)

theorem reference_density (T : Target K) (U : Primal K φ p) (V : Primal K φ₀ p₀)
    {D : ℝ} (h : ∀ x, Real.exp (-D) ≤ jacobian p x / jacobian p₀ x) :
    ∃ r : L K ℝ, ∀ g : Plane → ℝ, ∀ w : L K ℝ, ⇑w =ᵐ[volume.restrict K] g →
      ⟪r,w⟫ = ∫ s, g (p s) ∂jacMeasure p₀ := by
  obtain ⟨r,hr,eq⟩ := (U.jac.continuous.measurableEmbedding U.injective).exists_measurable_extend
    ((measurable_jacobian p₀).div (measurable_jacobian p)) (fun _ => inferInstance)
  have hq (x : Plane) : r (p x) = jacobian p₀ x / jacobian p x := congrFun eq x
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using T.compact.measure_lt_top⟩
  have hm : MemLp r 2 (volume.restrict K) := by
    refine MemLp.of_bound hr.aestronglyMeasurable (Real.exp D) ?_
    filter_upwards [Oscillation.ae_inside T.convex] with y hy
    rw [← U.image T] at hy
    obtain ⟨x,rfl⟩ := hy
    rw [hq,Real.norm_eq_abs,abs_of_pos (div_pos (V.det_pos x) (U.det_pos x)),
      ← inv_div,inv_le_comm₀ (div_pos (U.det_pos x) (V.det_pos x))
        (Real.exp_pos _)]
    rw [← Real.exp_neg]
    exact h x
  refine ⟨hm.toLp r,fun g w hw => ?_⟩
  have e : volume.restrict (interior K) = volume.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (T.convex.addHaar_frontier volume)⟩
  have he := integral_image_eq_integral_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (U.jac x).hasFDerivAt.hasFDerivWithinAt) U.injective.injOn (fun y => g y*r y)
  rw [image_univ,U.image T] at he
  simp only [e,Measure.restrict_univ,smul_eq_mul] at he
  rw [L2.inner_def,V.jac_integral T]
  refine Eq.trans ?_ (Eq.trans he ?_)
  · apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp,hw] with y h1 h2
    rw [h1,h2,Real.inner_apply,mul_comm]
  · apply integral_congr_ae
    filter_upwards with x
    change |jacobian p x| * (g (p x) * r (p x)) = _
    rw [abs_of_pos (U.det_pos x),hq]
    have := U.det_pos x
    field_simp


variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

theorem reference_mean (T : Target K) (U : Primal K φ p) (V : Primal K φ₀ p₀)
    {D : ℝ} (h : ∀ x, Real.exp (-D) ≤ jacobian p x / jacobian p₀ x)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W) :
    ∃ m : space T.compact W hw →L[ℝ] ℝ, m (unitTest T.compact W hw) = volume.real K ∧
      m (unitTest T.compact W hw) ≠ 0 ∧
      ∀ u : tests, m (test (A T.compact) (derivL W T.compact hw) u) =
        ∫ x, u.val (p x) ∂jacMeasure p₀ := by
  obtain ⟨r,hr⟩ := reference_density T U V h
  let m := (innerSL ℝ r).comp (J T.compact W hw)
  have eq (u : tests) : m (test (A T.compact) (derivL W T.compact hw) u) =
      ∫ x, u.val (p x) ∂jacMeasure p₀ := by
    exact hr u.val (A T.compact u)
      (realize_ae T.compact tests.subtype (fun u => (tests_smooth u).continuous) u)
  have e : m (unitTest T.compact W hw) = volume.real K := by
    rw [unitTest,eq]
    change (∫ _ : Plane, (1:ℝ) ∂jacMeasure p₀) = _
    rw [integral_const,smul_eq_mul,mul_one,measureReal_def,V.total T,measureReal_def]
  exact ⟨m,e,e.symm ▸ T.balanced.1.ne',eq⟩

#print axioms reference_mean
end PolarVolumes.Linearization.Model

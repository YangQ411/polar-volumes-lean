import Results.CWeakMap
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

lemma back_smooth (x₀ : E) (S : M) (ρ : ℝ) : ContDiff ℝ ∞ (back x₀ S ρ) :=
  fourEquiv.symm.contDiff.comp ((inv_smooth x₀ S ρ).comp fourEquiv.contDiff)

lemma F_ae (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V) (hD : IsOpen D)
    (hi : MapsTo (F x₀ S ρ) V D) {p : Z → Prop} (he : ∀ᵐ z ∂volume.restrict D, p z) :
    ∀ᵐ z ∂volume.restrict V, p (F x₀ S ρ z) := by
  rw [ae_iff,Measure.restrict_apply' hD.measurableSet] at he
  rw [ae_iff,Measure.restrict_apply' ho.measurableSet]
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((back_smooth x₀ S ρ).differentiable (by simp)).differentiableOn he)
  exact fun z hz => ⟨F x₀ S ρ z,⟨hz.1,hi hz.2⟩,F_left hs hρ x₀ z⟩

lemma F_integral (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V)
    (x₀ : E) (g : Z → ℝ) :
    (∫ z in F x₀ S ρ '' V, g z) = (ρ^4 * S.det) * ∫ z in V, g (F x₀ S ρ z) := by
  have hd := hs.det_pos
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet
    (fun z _ => (F_deriv x₀ S ρ z).hasFDerivWithinAt) (F_left hs hρ x₀).injective.injOn g
  simpa only [F_det,abs_of_pos (by positivity : 0 < ρ^4*S.det),smul_eq_mul,integral_const_mul]
    using he

theorem F_L2 (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V) (hi : MapsTo (F x₀ S ρ) V D)
    {g : Z → ℝ} (hm : StronglyMeasurable g) (hg : MemLp g 2 (volume.restrict D)) :
    MemLp (g ∘ F x₀ S ρ) 2 (volume.restrict V) ∧
    (∫ z in V, (g (F x₀ S ρ z))^2) ≤ (ρ^4*S.det)⁻¹ * ∫ z in D, (g z)^2 := by
  have hd := hs.det_pos
  have hp : 0 < ρ^4 * S.det := by positivity
  have ht := hm.comp_measurable (F_smooth x₀ S ρ).continuous.measurable
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ho.measurableSet
    (fun z _ => (F_deriv x₀ S ρ z).hasFDerivWithinAt) (F_left hs hρ x₀).injective.injOn
    (fun z => (g z)^2)
  have hg' : IntegrableOn (fun z => (g z)^2) D := hg.integrable_sq
  constructor
  · apply (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr
    have hh := h.mp (hg'.mono_set hi.image_subset)
    refine (Integrable.const_mul hh (ρ^4 * S.det)⁻¹).congr ?_
    filter_upwards with x
    dsimp only [Function.comp_apply]
    rw [F_det,abs_of_pos hp,smul_eq_mul,inv_mul_cancel_left₀ hp.ne']
  apply (le_inv_mul_iff₀ hp).mpr
  rw [← F_integral hs hρ ho x₀ (fun z => (g z)^2)]
  exact setIntegral_mono_set hg' (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hi.image_subset hx)

#print axioms F_L2
#print axioms F_ae
end PolarVolumes.Schauder.Newton.Affine
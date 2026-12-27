import Results.LiftArea

noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Set
open scoped ENNReal Real Matrix

variable (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)

def corner (q : Plane) := T (q - q₀)
def fromCorner (t : Plane) := T.symm t + q₀
def liftPoint (z : Fin 2 → ℂ) := fromCorner T q₀ (y z)
def sector : Set Plane := corner T q₀ ⁻¹' quadrant
def areaFactor : ℝ := (4 * π)^2 * |LinearMap.det T.toLinearMap|

theorem areaFactor_pos : 0 < areaFactor T := by
  exact mul_pos (by positivity) (abs_pos.mpr T.isUnit_det'.ne_zero)

theorem quadrant_measurable : MeasurableSet quadrant := by
  have h : quadrant = univ.pi (fun _ : Fin 2 => Ici (0:ℝ)) := by
    ext t
    exact ⟨fun h i _ => h i,fun h i => h i (mem_univ _)⟩
  rw [h]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ici

theorem sector_measurable : MeasurableSet (sector T q₀) :=
  quadrant_measurable.preimage (T.continuous_of_finiteDimensional.measurable.comp
    (measurable_id.sub_const _))

theorem fromCorner_measurable : Measurable (fromCorner T q₀) :=
  T.symm.continuous_of_finiteDimensional.measurable.add_const _

theorem liftPoint_measurable : Measurable (liftPoint T q₀) :=
  (fromCorner_measurable T q₀).comp y_measurable

theorem fromCorner_volume :
    Measure.map (fromCorner T q₀) volume =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| • volume := by
  have e : fromCorner T q₀ = (· + q₀) ∘ T.symm.toLinearMap := rfl
  have h : Measurable (fun q => q + q₀) := measurable_id.add_const _
  rw [e,← Measure.map_map h T.symm.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume T.symm.isUnit_det'.ne_zero,
    T.det_coe_symm,inv_inv,Measure.map_smul _ h.aemeasurable,map_add_right_eq_self]

theorem liftPoint_push :
    Measure.map (liftPoint T q₀) volume =
      ENNReal.ofReal (areaFactor T) • volume.restrict (sector T q₀) := by
  have e : liftPoint T q₀ = fromCorner T q₀ ∘ y := rfl
  have h : fromCorner T q₀ ⁻¹' sector T q₀ = quadrant := by
    ext t
    simp [sector,fromCorner,corner]
  rw [e,← Measure.map_map (fromCorner_measurable T q₀) y_measurable,y_push,
    Measure.map_smul _ (fromCorner_measurable T q₀).aemeasurable,← h,
    ← Measure.restrict_map (fromCorner_measurable T q₀) (sector_measurable T q₀),
    fromCorner_volume,Measure.restrict_smul,smul_smul,areaFactor,ENNReal.ofReal_mul (by positivity)]

theorem liftPoint_restrict {s : Set Plane} (hs : MeasurableSet s) :
    Measure.map (liftPoint T q₀) (volume.restrict (liftPoint T q₀ ⁻¹' s)) =
      ENNReal.ofReal (areaFactor T) • volume.restrict (s ∩ sector T q₀) := by
  rw [← Measure.restrict_map (liftPoint_measurable T q₀) hs,liftPoint_push,
    Measure.restrict_smul,Measure.restrict_restrict hs]

theorem liftPoint_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set Plane} (hs : MeasurableSet s) (F : Plane → E)
    (hF : AEStronglyMeasurable F (volume.restrict (s ∩ sector T q₀))) :
    ∫ z in liftPoint T q₀ ⁻¹' s, F (liftPoint T q₀ z) =
      areaFactor T • ∫ q in s ∩ sector T q₀, F q := by
  have hm : AEStronglyMeasurable F
      (Measure.map (liftPoint T q₀) (volume.restrict (liftPoint T q₀ ⁻¹' s))) := by
    rw [liftPoint_restrict T q₀ hs]
    exact hF.smul_measure _
  rw [← integral_map (liftPoint_measurable T q₀).aemeasurable hm,liftPoint_restrict T q₀ hs,
    integral_smul_measure,ENNReal.toReal_ofReal (areaFactor_pos T).le]

theorem liftPoint_ae {s : Set Plane} (hs : MeasurableSet s) {P : Plane → Prop}
    (h : ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀), P q) :
    ∀ᵐ z ∂volume.restrict (liftPoint T q₀ ⁻¹' s), P (liftPoint T q₀ z) := by
  apply ae_of_ae_map (liftPoint_measurable T q₀).aemeasurable
  rw [liftPoint_restrict T q₀ hs]
  exact Measure.ae_smul_measure h _

theorem liftPoint_integrable {E : Type*} [NormedAddCommGroup E]
    {s : Set Plane} (hs : MeasurableSet s) (F : Plane → E)
    (hF : AEStronglyMeasurable F (volume.restrict (s ∩ sector T q₀))) :
    IntegrableOn (F ∘ liftPoint T q₀) (liftPoint T q₀ ⁻¹' s) ↔ IntegrableOn F (s ∩ sector T q₀) := by
  have hm : AEStronglyMeasurable F
      (Measure.map (liftPoint T q₀) (volume.restrict (liftPoint T q₀ ⁻¹' s))) := by
    rw [liftPoint_restrict T q₀ hs]
    exact hF.smul_measure _
  unfold IntegrableOn
  rw [← integrable_map_measure hm (liftPoint_measurable T q₀).aemeasurable,
    liftPoint_restrict T q₀ hs,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (areaFactor_pos T)).ne' ENNReal.ofReal_ne_top]

#print axioms liftPoint_push
#print axioms liftPoint_integral
#print axioms liftPoint_integrable
end PolarVolumes.LocalLift
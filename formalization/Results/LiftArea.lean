import Results.PolarArea
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Set
open scoped ENNReal Real Matrix

def radius (z : ℂ) := ‖z‖^2 / 4
def y (z : Fin 2 → ℂ) : Plane := fun i => radius (z i)
def quadrant : Set Plane := {t | ∀ i, 0 ≤ t i}

theorem radius_measurable : Measurable radius := by unfold radius; fun_prop
theorem y_measurable : Measurable y := by unfold y radius; fun_prop

theorem radius_cdf (a : ℝ) :
    volume (radius ⁻¹' Iic a) = ENNReal.ofReal (4 * π) * ENNReal.ofReal a := by
  by_cases ha : 0 ≤ a
  · have e : radius ⁻¹' Iic a = Metric.closedBall 0 (Real.sqrt (4*a)) := by
      ext z
      rw [mem_preimage,mem_Iic,Metric.mem_closedBall,dist_zero_right,radius,
        Real.le_sqrt (norm_nonneg _) (by positivity)]
      constructor <;> intro h <;> linarith
    rw [e,Complex.volume_closedBall,← ENNReal.ofReal_pow (by positivity),Real.sq_sqrt (by positivity),
      ← ENNReal.ofReal_coe_nnreal,NNReal.coe_real_pi,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have e : radius ⁻¹' Iic a = ∅ := by
      ext z
      simp only [mem_preimage,mem_Iic,mem_empty_iff_false,iff_false]
      exact not_le.mpr (lt_of_lt_of_le (lt_of_not_ge ha) (by unfold radius; positivity))
    rw [e,measure_empty,ENNReal.ofReal_of_nonpos (lt_of_not_ge ha).le,mul_zero]

theorem radius_push :
    Measure.map radius volume = ENNReal.ofReal (4 * π) • (volume.restrict (Ici (0:ℝ))) := by
  symm
  have hc (a : ℝ) :
      (ENNReal.ofReal (4 * π) • (volume.restrict (Ici (0:ℝ))) : Measure ℝ) (Iic a) =
      (Measure.map radius volume) (Iic a) := by
    rw [Measure.map_apply radius_measurable measurableSet_Iic,radius_cdf,smul_apply,
      smul_eq_mul,Measure.restrict_apply measurableSet_Iic,inter_comm,Ici_inter_Iic,
      Real.volume_Icc,sub_zero]
  apply Measure.ext_of_Ioc'
  · intro a b _
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (show Ioc a b ⊆ Iic b from Ioc_subset_Iic_self))
    rw [hc,Measure.map_apply radius_measurable measurableSet_Iic,radius_cdf]
    finiteness
  intro a b h
  have h₀ : (Measure.map radius volume) (Iic a) ≠ ∞ := by
    rw [Measure.map_apply radius_measurable measurableSet_Iic,radius_cdf]
    finiteness
  rw [← Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr h.le) nullMeasurableSet_Iic
    (by rw [hc]; exact h₀),hc,hc,
    measure_sdiff (Iic_subset_Iic.mpr h.le) nullMeasurableSet_Iic h₀]


theorem y_push :
    Measure.map y volume = ENNReal.ofReal ((4 * π)^2) • volume.restrict quadrant := by
  let m := ENNReal.ofReal (4 * π) • volume.restrict (Ici (0:ℝ))
  have : SigmaFinite m := by
    change SigmaFinite (Real.toNNReal (4 * π) • volume.restrict (Ici (0:ℝ)))
    infer_instance
  have h₁ : Measure.pi (fun _ : Fin 2 => m) = Measure.map y volume := by
    apply Measure.pi_eq
    intro s hs
    have h : y ⁻¹' univ.pi s = univ.pi (fun i => radius ⁻¹' s i) := by
      ext z
      simp [y]
    rw [Measure.map_apply y_measurable (MeasurableSet.univ_pi hs),h,volume_pi_pi]
    apply Finset.prod_congr rfl
    intro i _
    unfold m
    rw [← radius_push,Measure.map_apply radius_measurable (hs i)]
  rw [← h₁]
  apply Measure.pi_eq
  intro s hs
  have h : univ.pi s ∩ quadrant = univ.pi (fun i => s i ∩ Ici (0:ℝ)) := by
    ext t
    simp [quadrant,forall_and]
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply (MeasurableSet.univ_pi hs),h,volume_pi_pi,
    ENNReal.ofReal_pow (by positivity),Fin.prod_univ_two,Fin.prod_univ_two]
  unfold m
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.restrict_apply (hs 0),Measure.restrict_apply (hs 1)]
  ring

theorem y_restrict {s : Set Plane} (hs : MeasurableSet s) :
    Measure.map y (volume.restrict (y ⁻¹' s)) =
      ENNReal.ofReal ((4 * π)^2) • volume.restrict (s ∩ quadrant) := by
  rw [← Measure.restrict_map y_measurable hs,y_push,Measure.restrict_smul,Measure.restrict_restrict hs]

theorem y_lintegral {s : Set Plane} (hs : MeasurableSet s) (F : Plane → ℝ≥0∞)
    (hF : AEMeasurable F (volume.restrict (s ∩ quadrant))) :
    ∫⁻ z in y ⁻¹' s, F (y z) =
      ENNReal.ofReal ((4 * π)^2) * ∫⁻ t in s ∩ quadrant, F t := by
  have hm : AEMeasurable F (Measure.map y (volume.restrict (y ⁻¹' s))) := by
    rw [y_restrict hs]
    exact hF.smul_measure _
  rw [← lintegral_map' hm y_measurable.aemeasurable,y_restrict hs,lintegral_smul_measure,smul_eq_mul]

theorem y_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set Plane} (hs : MeasurableSet s) (F : Plane → E)
    (hF : AEStronglyMeasurable F (volume.restrict (s ∩ quadrant))) :
    ∫ z in y ⁻¹' s, F (y z) = (4 * π)^2 • ∫ t in s ∩ quadrant, F t := by
  have hm : AEStronglyMeasurable F (Measure.map y (volume.restrict (y ⁻¹' s))) := by
    rw [y_restrict hs]
    exact hF.smul_measure _
  rw [← integral_map y_measurable.aemeasurable hm,y_restrict hs,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

#print axioms y_push
#print axioms y_integral
#print axioms y_lintegral
end PolarVolumes.LocalLift
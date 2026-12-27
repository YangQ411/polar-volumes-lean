import Fwd.Measure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Matrix
open scoped ENNReal Real Matrix ContDiff Classical
namespace Extremal
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

theorem int_partial (f : Domain → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : Domain) :
    Integrable (fun x => fderiv ℝ f x v) ∧ (∫ x, fderiv ℝ f x v) = 0 := by
  have h : Integrable (fun x => fderiv ℝ f x v) := by
    refine ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ?_
    exact (hc.fderiv ℝ).comp_left (g:=fun L => L v) rfl
  refine ⟨h,?_⟩
  let _ : (volume : Measure Domain).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=fun _ : Domain => (1:ℝ)) (g:=f) (v:=v)
    (by simp) (by simpa) (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa using e

theorem int_div (F : Domain → Domain) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) :
    (∫ x, LinearMap.trace ℝ Domain (fderiv ℝ F x).toLinearMap) = 0 := by
  let r := fun i => (frame.coord i).toContinuousLinearMap
  have h (i) := int_partial (r i ∘ F) ((r i).contDiff.comp hF)
    (hc.comp_left (map_zero _)) (frame i)
  have ht (x) : LinearMap.trace ℝ Domain (fderiv ℝ F x).toLinearMap =
      ∑ i, fderiv ℝ (r i ∘ F) x (frame i) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ frame, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_comp x (r i).differentiableAt (hF.differentiable (by simp) x),
      (r i).fderiv]
    simp [LinearMap.toMatrix_apply, r]
  simp_rw [ht]
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

theorem int_weight (w φ : Domain → ℝ) (Z : Domain → Domain)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hz : ContDiff ℝ ∞ Z) (B : Domain → ℝ)
    (he : ∀ x, w x * B x = w x * LinearMap.trace ℝ Domain (fderiv ℝ Z x).toLinearMap +
      fderiv ℝ w x (Z x)) :
    (∫ x, w x * (φ x * B x + fderiv ℝ φ x (Z x))) = 0 := by
  have H := int_div ((φ * w) • Z) ((hp.mul hw).smul hz) (hc.mul_right.smul_right)
  refine Eq.trans ?_ H
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have dw := hw.differentiable (by simp) x
  have dp := hp.differentiable (by simp) x
  have dz := hz.differentiable (by simp) x
  dsimp only
  erw [fderiv_smul (dp.mul dw) dz]
  change _ = LinearMap.trace ℝ Domain
    ((φ x * w x) • (fderiv ℝ Z x).toLinearMap +
      (fderiv ℝ (φ * w) x).toLinearMap.smulRight (Z x))
  rw [map_add,map_smul,LinearMap.trace_smulRight,fderiv_mul dp dw]
  simp only [ContinuousLinearMap.coe_coe,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  linear_combination φ x * he x
end Extremal
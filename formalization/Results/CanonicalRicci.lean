import Results.CanonicalLevi
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace PolarVolumes.Analytic
open Set Filter
open scoped Classical ContDiff Topology ComplexConjugate
namespace Levi

/-- Local Ricci coefficients in holomorphic coordinates, with conjugate slot first.
On a positive Hermitian metric the determinant is real and positive. -/
def ricci (f : W → ℝ) (z u v : W) :=
  -form (fun w => Real.log (matrix f w).det.re) z u v

def lin : W →L[ℝ] ℝ := (-2:ℝ) •
  (Complex.reCLM.comp (ContinuousLinearMap.proj 2 : W →L[ℝ] ℂ))

def affine (b : ℝ) (w : W) := b + lin w
def logBranch (z w : W) : W := fun _ => Complex.log (w 2 / z 2)

theorem branch_analytic {z : W} (hz : z ∈ cylinder) : AnalyticAt ℂ (logBranch z) z := by

  have h : AnalyticAt ℂ (fun y : W => y 2 / z 2) z :=
    ((ContinuousLinearMap.proj 2 : W →L[ℂ] ℂ).analyticAt z).div analyticAt_const hz
  exact AnalyticAt.pi (f := fun (_ : Fin 3) (y : W) => Complex.log (y 2 / z 2))
    (fun _ => h.clog (by rw [div_self hz];exact Complex.one_mem_slitPlane))

theorem affine_zero (b : ℝ) (z u v : W) : form (affine b) z u v = 0 := by
  have h : fderiv ℝ (affine b) = fun _ => lin := by
    funext w
    exact (lin.hasFDerivAt.const_add b).fderiv
  simp [form,L,H,h]

theorem branch_zero {z : W} (hz : z ∈ cylinder) (b : ℝ) (u v : W) :
    form (affine b ∘ logBranch z) z u v = 0 := by
  have hf : ContDiffAt ℝ 2 (affine b) (logBranch z z) :=
    contDiffAt_const.add lin.contDiff.contDiffAt
  rw [form_comp (branch_analytic hz) hf,affine_zero]

theorem density_real (f : W → ℝ) (z : W) :
    (density f z).re = (matrix f z).det.re * ‖z 2‖ ^ 2 := by
  rw [density,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re]
  rw [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem log_density {f : W → ℝ} {z : W} (hz : z ∈ cylinder) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ w in 𝓝 z, density f w = c) :
    (fun w => Real.log (matrix f w).det.re) =ᶠ[𝓝 z]
      affine (Real.log c - 2 * Real.log ‖z 2‖) ∘ logBranch z := by
  filter_upwards [hd,Patch.open_cylinder.eventually_mem hz] with y hy hn
  have h : (matrix f y).det.re * ‖y 2‖^2 = c := by
    rw [← density_real,hy,Complex.ofReal_re]
  have h₁ : ‖y 2‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have h₂ : ‖z 2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hl := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul (h.trans_ne hc.ne')) (pow_ne_zero _ h₁),Real.log_pow] at hl
  change Real.log (matrix f y).det.re = Real.log c - 2 * Real.log ‖z 2‖ +
    -2 * (Complex.log (y 2 / z 2)).re
  rw [Complex.log_re,norm_div,Real.log_div h₁ h₂]
  norm_num at hl
  linarith

theorem ricci_zero {f : W → ℝ} {z : W} (hz : z ∈ cylinder) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ w in 𝓝 z, density f w = c) (u v : W) : ricci f z u v = 0 := by
  rw [ricci,form_congr (log_density hz hc hd),branch_zero hz,neg_zero]

open scoped ComplexOrder
variable {f : W → ℝ} {z : W}

theorem matrix_cont (hf : ContDiffAt ℝ 2 f z) : ContinuousAt (matrix f) z := by
  have h := (hf.fderiv_right (m:=1) (by norm_num)).continuousAt_fderiv (by simp)
  have hh (u v : W) : ContinuousAt (fun y => H f y u v) z :=
    (h.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hl (u v : W) : ContinuousAt (fun y => L f y u v) z :=
    ((hh _ _).add (hh _ _)).div_const _
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact ((hl _ _).ofReal).add (continuousAt_const.mul (hl _ _).ofReal)

theorem density_cont (hf : ContDiffAt ℝ 2 f z) : ContinuousAt (density f) z :=
  (continuous_id.matrix_det.continuousAt.comp (matrix_cont hf)).mul
    (((continuous_apply 2).continuousAt).mul ((continuous_apply 2).continuousAt).star)

theorem extend_density (hf : ContDiffAt ℝ 2 f z) {c : ℝ}
    (hd : ∀ y ∈ torus, density f y = c) : density f z = c := by
  have h : (𝓝[torus] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_torus z)
  exact tendsto_nhds_unique (density_cont hf).continuousWithinAt
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hd y hy).symm))

theorem extend_positive (hf : ContDiffAt ℝ 2 f z) {c : ℝ} (hc : 0 < c)
    (hd : ∀ y ∈ torus, density f y = c) (hp : ∀ y ∈ torus, (matrix f y).PosDef) :
    (matrix f z).PosDef := by
  have h : (𝓝[torus] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_torus z)
  have hs : (matrix f z).PosSemidef := isClosed_setOfPred_posSemidef.mem_of_tendsto
    ((matrix_cont hf).continuousWithinAt (s := torus))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (hp y hy).posSemidef)
  apply hs.posDef_iff_det_ne_zero.mpr
  exact left_ne_zero_of_mul ((extend_density hf hd).trans_ne (Complex.ofReal_ne_zero.mpr hc.ne'))

theorem extend_ricci (hz : z ∈ cylinder) {c : ℝ} (hc : 0 < c)
    (hf : ∀ y ∈ cylinder, ContDiffAt ℝ 2 f y)
    (hd : ∀ y ∈ torus, density f y = c) (u v : W) : ricci f z u v = 0 := by
  apply ricci_zero hz hc
  filter_upwards [Patch.open_cylinder.eventually_mem hz] with y hy
  exact extend_density (hf y hy) hd

end Levi
end PolarVolumes.Analytic

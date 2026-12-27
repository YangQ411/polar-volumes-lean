import Results.IntrinsicCone
import Results.RealCurvature

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} (A : W →L[ℂ] W)

theorem real_pair_diff (hf : ContDiffAt ℝ 4 f z) :
    DifferentiableAt ℝ (normalizedMetric f) z := by
  have h₂ := (hf.fderiv_right (m:=3) (by norm_num)).fderiv_right (m:=2) (by norm_num)
  have h : ContDiffAt ℝ 2 (normalizedMetric f) z := by
    unfold normalizedMetric
    fun_prop
  exact h.differentiableAt (by simp)

theorem radial_derivative (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (x y : W) :
    H f z x y =
      normalizedMetric f z (A x + Christoffel (matrix f) z x (A z)) y +
      fderiv ℝ f z (Christoffel (matrix f) z x y) := by
  let g := normalizedMetric f
  have dg := (real_pair_diff hf).hasFDerivAt
  have h₁ := (dg.clm_apply (A.restrictScalars ℝ).hasFDerivAt).clm_apply (hasFDerivAt_const y z)
  have h₂ := ((hf.fderiv_right (m:=3) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const y z)
  have eq : (fun t => normalizedMetric f t (A t) y) =ᶠ[𝓝 z] fun t => fderiv ℝ f t y :=
    he.mono fun _ ht => ht y
  have h := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq eq)) x
  have hw := real_compatible hf hp x (A z) y
  rw [((dg.clm_apply (hasFDerivAt_const (A z) z)).clm_apply (hasFDerivAt_const y z)).fderiv] at hw
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,
    map_zero,zero_add,he.self_of_nhds] at h hw
  change normalizedMetric f z (A x) y + fderiv ℝ (normalizedMetric f) z x (A z) y = _ at h
  rw [hw] at h
  rw [H,map_add,add_apply]
  linarith

theorem christoffel_I_I (x y : W) :
    Christoffel (matrix f) z (Complex.I • x) (Complex.I • y) =
      -Christoffel (matrix f) z x y := by
  rw [Christoffel,Christoffel,gamma_I,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,
    Complex.I_mul_I,neg_one_smul]

theorem euler_derivative (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (x : W) :
    A x + Christoffel (matrix f) z x (A z) = x := by
  let r := A x + Christoffel (matrix f) z x (A z)
  have ih : A (Complex.I • x) + Christoffel (matrix f) z (Complex.I • x) (A z) = Complex.I • r := by
    rw [map_smul,Christoffel,gamma_I,Matrix.smul_mulVec,smul_add]
    rfl
  have h (y : W) : normalizedMetric f z r y = normalizedMetric f z x y := by
    have ht := radial_derivative A hf hp he x y
    have hu := radial_derivative A hf hp he (Complex.I • x) (Complex.I • y)
    rw [ih,christoffel_I_I,map_neg,metric_J (hf.of_le (by norm_num))] at hu
    change H f z x y = normalizedMetric f z r y + _ at ht
    have hw := metric_apply f z x y
    rw [L] at hw
    linarith
  by_contra hne
  have h₀ : r-x ≠ 0 := sub_ne_zero.mpr hne
  have ha := (normalized_positive (hf.of_le (by norm_num)) hp _ h₀).1
  rw [map_sub (normalizedMetric f z),sub_apply,h,sub_self] at ha
  exact lt_irrefl _ ha

#print axioms euler_derivative
end PolarVolumes.Analytic.Levi.Kaehler

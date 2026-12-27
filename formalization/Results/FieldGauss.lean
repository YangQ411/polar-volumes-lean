import Results.AmbientCurvature

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} {X Y Z : W → W}

def annihilator (f : W → ℝ) (Z : W → W) (t : W) := fderiv ℝ f t (Z t)

def fieldCurve (f : W → ℝ) (A : W →L[ℂ] W) (X Y Z : W → W) (t : W) :=
  fieldDerivative f A X (fieldDerivative f A Y Z) t -
    fieldDerivative f A Y (fieldDerivative f A X Z) t -
    induced f A (comm X Y t) Z t

variable (A : W →L[ℂ] W) (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (A t) = 2 * f t) (hz : 2 * f z = 1)
include hf hp he

theorem normal_component (hZ : DifferentiableAt ℝ Z z) (y : W)
    (hy : fderiv ℝ (annihilator f Z) z y = 0) :
    fderiv ℝ f z (along f y Z z) = -normalizedMetric f z y (Z z) := by
  have df := (hf.self_of_nhds.fderiv_right (m:=3) (by norm_num)).differentiableAt (by simp)
  have h : fderiv ℝ f z (fderiv ℝ Z z y) + H f z y (Z z) = 0 := by
    unfold annihilator at hy
    rw [(df.hasFDerivAt.clm_apply hZ.hasFDerivAt).fderiv] at hy
    exact hy
  rw [hess_cov A hf hp he] at h
  rw [along,map_add]
  linarith

include hr hz
theorem variable_twice (hY : DifferentiableAt ℝ Y z) (hZ : ContDiffAt ℝ 2 Z z)
    (hx : fderiv ℝ f z (X z) = 0)
    (hy : fderiv ℝ (annihilator f Z) z (Y z) = 0) :
    fieldDerivative f A X (fieldDerivative f A Y Z) z =
      projection f A z (along f (X z) (ambient f Y Z) z) +
      normalizedMetric f z (Y z) (Z z) • X z := by
  have hj : projection f A z (X z) = X z := project_tangent A hx
  have hv : fderiv ℝ f z (ambient f Y Z z) = -normalizedMetric f z (Y z) (Z z) :=
    normal_component A hf hp he (hZ.differentiableAt (by simp)) _ hy
  change induced f A (X z) (fun t => proj f A t (ambient f Y Z t)) z = _
  rw [induced_proj A hf.self_of_nhds hp.self_of_nhds he hr.self_of_nhds
    (hz.trans_ne one_ne_zero) (ambient_diff hf hp hY hZ),rat,hz,hv,hj,div_one,neg_smul,sub_neg_eq_add]

theorem variable_gauss (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z)
    (hZ : ContDiffAt ℝ 2 Z z) (hx : fderiv ℝ f z (X z) = 0) (hy : fderiv ℝ f z (Y z) = 0)
    (dx : fderiv ℝ (annihilator f Z) z (X z) = 0) (dy : fderiv ℝ (annihilator f Z) z (Y z) = 0) :
    fieldCurve f A X Y Z z =
      curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds (Y z) (Z z) (X z) +
        normalizedMetric f z (Y z) (Z z) • X z - normalizedMetric f z (X z) (Z z) • Y z := by
  have ht : projection f A z
      (curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds (Y z) (Z z) (X z)) =
      curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds (Y z) (Z z) (X z) :=
    project_tangent A (radial_slot A hf hp he _ _ _)
  rw [fieldCurve,variable_twice A hf hp he hr hz hY hZ hx dy,
    variable_twice A hf hp he hr hz hX hZ hy dx,← ht,← ambient_curvature hf hp hX hY hZ,
    map_sub,map_sub]
  change _ - projection f A z (along f (comm X Y z) Z z) = _
  abel


theorem variable_ricci (ric : ∀ u w, ricci f z u w = 0) (y w : tangent f z) :
    ∃ B : tangent f z →ₗ[ℝ] tangent f z,
    (∀ (x : tangent f z) (X Y Z : W → W),
      X z = x.val → Y z = y.val → Z z = w.val →
      DifferentiableAt ℝ X z → DifferentiableAt ℝ Y z → ContDiffAt ℝ 2 Z z →
      (∀ u : tangent f z, fderiv ℝ (annihilator f Z) z u.val = 0) →
      (B x).val = fieldCurve f A X Y Z z) ∧
    LinearMap.trace ℝ (tangent f z) B = 4 * normalizedMetric f z y.val w.val := by
  obtain ⟨B,hB,htr⟩ := level_ricci A hf hp he hr hz ric y w
  refine ⟨B,?_,htr⟩
  intro x X Y Z e₁ e₂ e₃ hX hY hZ h
  have hx : fderiv ℝ f z (X z) = 0 := e₁.symm ▸ (show fderiv ℝ f z x.val = 0 from x.property)
  have hy : fderiv ℝ f z (Y z) = 0 := e₂.symm ▸ (show fderiv ℝ f z y.val = 0 from y.property)
  rw [hB,gauss A hf hp he hr hz x.property y.property w.property,
    variable_gauss A hf hp he hr hz hX hY hZ hx hy (by rw [e₁];exact h x) (by rw [e₂];exact h y),
    e₁,e₂,e₃]

#print axioms variable_gauss
#print axioms variable_ricci
end PolarVolumes.Analytic.Levi.Kaehler
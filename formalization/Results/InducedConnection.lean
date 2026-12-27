import Results.GaussConnection

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} (A : W →L[ℂ] W)

theorem induced_tangent (hr : fderiv ℝ f z (A z) = 2 * f z) (hz : 2 * f z ≠ 0) (x : W)
    (V : W → W) : fderiv ℝ f z (induced f A x V z) = 0 := by
  rw [induced,proj,map_sub,map_smul,hr,smul_eq_mul,rat,div_mul_cancel₀ _ hz,sub_self]

theorem proj_pairing (he : ∀ y, normalizedMetric f z (A z) y = fderiv ℝ f z y)
    {y : W} (hy : fderiv ℝ f z y = 0) (x : W) :
    normalizedMetric f z (proj f A z x) y = normalizedMetric f z x y := by
  rw [proj,map_sub,sub_apply,map_smul,smul_apply,he,hy,smul_zero,sub_zero]

theorem compatible_fields (hf : ContDiffAt ℝ 4 f z)
    (hp : (matrix f z).PosDef) (he : ∀ y, normalizedMetric f z (A z) y = fderiv ℝ f z y)
    {V Y : W → W} (hV : DifferentiableAt ℝ V z) (hY : DifferentiableAt ℝ Y z)
    (hv : fderiv ℝ f z (V z) = 0) (hy : fderiv ℝ f z (Y z) = 0) (x : W) :
    fderiv ℝ (fun t => normalizedMetric f t (V t) (Y t)) z x =
      normalizedMetric f z (induced f A x V z) (Y z) +
      normalizedMetric f z (V z) (induced f A x Y z) := by
  have hg := (real_pair_diff hf).hasFDerivAt
  have hw := real_compatible hf hp x (V z) (Y z)
  have ht : ContDiffAt ℝ 2 f z := hf.of_le (by norm_num)
  rw [((hg.clm_apply (hasFDerivAt_const (V z) z)).clm_apply (hasFDerivAt_const (Y z) z)).fderiv] at hw
  rw [((hg.clm_apply hV.hasFDerivAt).clm_apply hY.hasFDerivAt).fderiv,induced,induced,
    proj_pairing A he hy,metric_symm ht (V z),proj_pairing A he hv,metric_symm ht _ (V z)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,ContinuousLinearMap.flip_apply,
    map_zero,zero_add] at hw
  simp only [along,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    map_add,hw]
  ring

theorem tangential_torsion (hf : ContDiffAt ℝ 4 f z)
    {X Y : W → W} (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z)
    (hx : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (X t) = 0)
    (hy : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (Y t) = 0) :
    induced f A (X z) Y z - induced f A (Y z) X z =
      fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z) := by
  have df := (hf.fderiv_right (m:=3) (by norm_num)).differentiableAt (by simp)
  have h₀ (V : W → W) (d : DifferentiableAt ℝ V z)
      (h : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (V t) = 0) (u : W) :
      fderiv ℝ f z (fderiv ℝ V z u) + H f z u (V z) = 0 := by
    have eq : (fun t => fderiv ℝ f t (V t)) =ᶠ[𝓝 z] fun _ => 0 := h
    have r := DFunLike.congr_fun ((df.hasFDerivAt.clm_apply d.hasFDerivAt).unique
      ((hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq eq)) u
    exact r
  have hb : fderiv ℝ f z (fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)) = 0 := by
    rw [map_sub]
    have h₁ := h₀ X hX hx (Y z)
    have h₂ := h₀ Y hY hy (X z)
    rw [H,(hf.isSymmSndFDerivAt (by norm_num)).eq] at h₁
    rw [H] at h₂
    linarith
  change projection f A z (along f (X z) Y z) - projection f A z (along f (Y z) X z) = _
  rw [← map_sub,along,along,real_torsion_free (hf.of_le (by norm_num)) (X z) (Y z),add_sub_add_right_eq_sub]
  exact project_tangent A hb

#print axioms tangential_torsion
#print axioms compatible_fields
end PolarVolumes.Analytic.Levi.Kaehler

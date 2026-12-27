import Results.EulerDerivative

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ}

theorem christoffel_diff (hf : ContDiffAt ℝ 4 f z)
    (hp : (matrix f z).PosDef) (y w : W) :
    DifferentiableAt ℝ (fun t => Christoffel (matrix f) t y w) z := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [Christoffel,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have h (j : Fin 3) := gamma_diff (matrix_smooth hf) hp y i j
  exact (((h 0).mul_const _).add ((h 1).mul_const _)).add ((h 2).mul_const _)

theorem real_vector (G : W → Mat) {V : W → W} (hV : DifferentiableAt ℝ V z) (x : W) :
    realCov x G V z = fderiv ℝ V z x + Christoffel G z x (V z) := by
  funext i
  have h := (ContinuousLinearMap.proj i : W →L[ℝ] ℂ).hasFDerivAt.comp z hV.hasFDerivAt
  simp only [realCov,Pi.add_apply]
  erw [h.fderiv]
  rfl

theorem constant_twice (hf : ContDiffAt ℝ 4 f z)
    (hp : (matrix f z).PosDef) (x y w : W) :
    realCov x (matrix f) (realCov y (matrix f) (fun _ => w)) z =
      fderiv ℝ (fun t => Christoffel (matrix f) t y w) z x +
        Christoffel (matrix f) z x (Christoffel (matrix f) z y w) := by
  have eq : realCov y (matrix f) (fun _ => w) = fun t => Christoffel (matrix f) t y w := by
    funext t i
    simp [realCov]
  rw [eq]
  exact real_vector (matrix f) (christoffel_diff hf hp y w) x

variable (A : W →L[ℂ] W) (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
include A hf hp he

theorem hess_cov (x y : W) :
    H f z x y = normalizedMetric f z x y + fderiv ℝ f z (Christoffel (matrix f) z x y) := by
  rw [radial_derivative A hf.self_of_nhds hp.self_of_nhds he,
    euler_derivative A hf.self_of_nhds hp.self_of_nhds he]

theorem hess_cov_diff (x y w : W) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z x y w =
      normalizedMetric f z (Christoffel (matrix f) z x y) w +
      normalizedMetric f z y (Christoffel (matrix f) z x w) +
      (normalizedMetric f z x (Christoffel (matrix f) z y w) +
      fderiv ℝ f z (realCov x (matrix f) (realCov y (matrix f) (fun _ => w)) z)) := by
  have ht := hf.self_of_nhds
  have hu := hp.self_of_nhds
  have df := ht.fderiv_right (m:=3) (by norm_num)
  have ddf := df.fderiv_right (m:=2) (by norm_num)
  have dH := (((ddf.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y z)).clm_apply
    (hasFDerivAt_const w z))
  have dG : DifferentiableAt ℝ (fun t => normalizedMetric f t y w) z :=
    ((real_pair_diff ht).clm_apply (differentiableAt_const y)).clm_apply (differentiableAt_const w)
  have dr := (df.differentiableAt (by simp)).hasFDerivAt.clm_apply (christoffel_diff ht hu y w).hasFDerivAt
  have eq : (fun t => H f t y w) =ᶠ[𝓝 z]
      fun t => normalizedMetric f t y w + fderiv ℝ f t (Christoffel (matrix f) t y w) := by
    filter_upwards [eventually_eventually_nhds.mpr hf,eventually_eventually_nhds.mpr hp,
      eventually_eventually_nhds.mpr he] with t h₁ h₂ h₃
    exact hess_cov A h₁ h₂ h₃ y w
  have h := DFunLike.congr_fun (dH.unique ((dG.hasFDerivAt.fun_add dr).congr_of_eventuallyEq eq)) x
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
    map_zero,zero_add,real_compatible ht hu] at h
  have hr := hess_cov A hf hp he x (Christoffel (matrix f) z y w)
  rw [H] at hr
  rw [constant_twice ht hu,map_add]
  linarith

theorem radial_slot (x y w : W) :
    fderiv ℝ f z (curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y w x) = 0 := by
  have hx := hess_cov_diff A hf hp he x y w
  have hy := hess_cov_diff A hf hp he y x w
  have hh := (hf.self_of_nhds.fderiv_right (m:=3) (by norm_num)).isSymmSndFDerivAt (by norm_num)
  rw [hh.eq x y,real_torsion_free (hf.self_of_nhds.of_le (by norm_num)) x y] at hx
  rw [← real_commutator,map_sub]
  linarith

#print axioms radial_slot
end PolarVolumes.Analytic.Levi.Kaehler

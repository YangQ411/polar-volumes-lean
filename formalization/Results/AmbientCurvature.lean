import Results.TangentCurvature

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} {X Y Z : W → W}

theorem mv_diff (M : W → Mat)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) z)
    (hY : DifferentiableAt ℝ Y z) :
    DifferentiableAt ℝ (fun t => M t *ᵥ Y t) z := by
  apply differentiableAt_pi.mpr
  intro i
  have d (j : Fin 3) := (hM i j).mul (differentiableAt_pi.mp hY j)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  exact ((d 0).add (d 1)).add (d 2)

theorem mv_rule (M : W → Mat)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) z)
    (hY : DifferentiableAt ℝ Y z) (x : W) :
    fderiv ℝ (fun t => M t *ᵥ Y t) z x =
      fderiv ℝ (fun t => M t *ᵥ Y z) z x + M z *ᵥ fderiv ℝ Y z x := by
  funext i
  have d (j : Fin 3) : HasFDerivAt (fun t => Y t j)
      ((ContinuousLinearMap.proj j : W →L[ℝ] ℂ).comp (fderiv ℝ Y z)) z :=
    (ContinuousLinearMap.proj j : W →L[ℝ] ℂ).hasFDerivAt.comp z hY.hasFDerivAt
  have h (V : W → W) (hv : DifferentiableAt ℝ V z) :
      fderiv ℝ (fun t => V t i) z x = fderiv ℝ V z x i := by
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.proj i : W →L[ℝ] ℂ).hasFDerivAt.comp z hv.hasFDerivAt).fderiv x
  rw [Pi.add_apply,← h _ (mv_diff M hM hY),← h _ (mv_diff M hM (differentiableAt_const (Y z)))]
  have D (j : Fin 3) := (hM i j).hasFDerivAt.fun_mul (d j)
  have C (j : Fin 3) := (hM i j).hasFDerivAt.fun_mul (hasFDerivAt_const (Y z j) z)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [(((D 0).fun_add (D 1)).fun_add (D 2)).fderiv,
    (((C 0).fun_add (C 1)).fun_add (C 2)).fderiv]
  simp
  ring

variable (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t) (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
include hf hp

theorem variable_gamma_diff (hY : DifferentiableAt ℝ Y z) (i j : Fin 3) :
    DifferentiableAt ℝ (fun t => gamma (Y t) (matrix f) t i j) z := by
  have d (k : Fin 3) := (differentiableAt_pi.mp hY k).mul
    (gamma_diff (matrix_smooth hf.self_of_nhds) hp.self_of_nhds (unit k) i j)
  simp only [gamma_expand (v:=Y _),Fin.sum_univ_three]
  exact ((d 0).add (d 1)).add (d 2)

theorem variable_christ (hY : DifferentiableAt ℝ Y z) (hZ : DifferentiableAt ℝ Z z) (x : W) :
    fderiv ℝ (fun t => Christoffel (matrix f) t (Y t) (Z t)) z x =
      fderiv ℝ (fun t => Christoffel (matrix f) t (Y z) (Z z)) z x +
      Christoffel (matrix f) z (fderiv ℝ Y z x) (Z z) +
      Christoffel (matrix f) z (Y z) (fderiv ℝ Z z x) := by
  have e (U : W → W) : (fun t => Christoffel (matrix f) t (U t) (Z z)) =ᶠ[𝓝 z]
      fun t => Christoffel (matrix f) t (Z z) (U t) := by
    filter_upwards [hf] with t h
    exact real_torsion_free (h.of_le (by norm_num)) _ _
  have h := mv_rule (fun t => gamma (Y t) (matrix f) t) (variable_gamma_diff hf hp hY) hZ x
  change _ = fderiv ℝ (fun t => Christoffel (matrix f) t (Y t) (Z z)) z x + _ at h
  have h₀ := mv_rule (gamma (Z z) (matrix f))
    (gamma_diff (matrix_smooth hf.self_of_nhds) hp.self_of_nhds _) hY x
  change fderiv ℝ (fun t => Christoffel (matrix f) t (Y t) (Z t)) z x = _ at h
  change fderiv ℝ (fun t => Christoffel (matrix f) t (Z z) (Y t)) z x = _ at h₀
  rw [h,(e Y).fderiv_eq,(e (fun _ => Y z)).fderiv_eq,h₀,
    real_torsion_free (hf.self_of_nhds.of_le (by norm_num)) (fderiv ℝ Y z x)]
  rfl

def ambient (f : W → ℝ) (Y Z : W → W) (t : W) := along f (Y t) Z t

theorem ambient_diff (hY : DifferentiableAt ℝ Y z) (hZ : ContDiffAt ℝ 2 Z z) :
    DifferentiableAt ℝ (ambient f Y Z) z :=
  (((hZ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).clm_apply hY).add
    (mv_diff (fun t => gamma (Y t) (matrix f) t) (variable_gamma_diff hf hp hY)
      (hZ.differentiableAt (by simp)))


theorem ambient_twice (hY : DifferentiableAt ℝ Y z) (hZ : ContDiffAt ℝ 2 Z z) (x : W) :
    along f x (ambient f Y Z) z =
      realCov x (matrix f) (realCov (Y z) (matrix f) (fun _ => Z z)) z +
      along f (fderiv ℝ Y z x) Z z +
      fderiv ℝ (fderiv ℝ Z) z x (Y z) +
      Christoffel (matrix f) z (Y z) (fderiv ℝ Z z x) +
      Christoffel (matrix f) z x (fderiv ℝ Z z (Y z)) := by
  have dv := ((hZ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    hY.hasFDerivAt
  have dc : DifferentiableAt ℝ (fun t => Christoffel (matrix f) t (Y t) (Z t)) z :=
    mv_diff (fun t => gamma (Y t) (matrix f) t) (variable_gamma_diff hf hp hY)
      (hZ.differentiableAt (by simp))
  unfold ambient along
  rw [(dv.fun_add dc.hasFDerivAt).fderiv,constant_twice hf.self_of_nhds hp.self_of_nhds]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    variable_christ hf hp hY (hZ.differentiableAt (by simp))]
  simp only [Christoffel,Matrix.mulVec_add]
  abel

omit hf hp in
theorem along_sub (u v : W) : along f (u-v) Z z = along f u Z z - along f v Z z := by
  have h : gamma (u-v) (matrix f) z = gamma u (matrix f) z - gamma v (matrix f) z := by
    ext i j
    rw [gamma_expand, Matrix.sub_apply, gamma_expand u, gamma_expand v]
    simp [sub_mul,Finset.sum_sub_distrib]
  rw [along,along,along,map_sub,Christoffel,h,Matrix.sub_mulVec,Christoffel,Christoffel]
  abel

def comm (X Y : W → W) (z : W) := fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

theorem ambient_curvature (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z)
    (hZ : ContDiffAt ℝ 2 Z z) :
    along f (X z) (ambient f Y Z) z - along f (Y z) (ambient f X Z) z -
      along f (comm X Y z) Z z =
      curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds (Y z) (Z z) (X z) := by
  rw [ambient_twice hf hp hY hZ,ambient_twice hf hp hX hZ,
    (hZ.isSymmSndFDerivAt (by simp)).eq (X z) (Y z),comm,along_sub,← real_commutator]
  abel

#print axioms ambient_curvature
end PolarVolumes.Analytic.Levi.Kaehler
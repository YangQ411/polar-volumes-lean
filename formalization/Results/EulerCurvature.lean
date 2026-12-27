import Results.EulerDerivative
noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder

variable {z : W} {f : W → ℝ} (A : W →L[ℂ] W)
    (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
theorem annihilation (M : W → Mat) (A : W →L[ℂ] W) (x q : W)
    (hd : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) z)
    (he : ∀ᶠ t in 𝓝 z, M t *ᵥ A t = q) (i : Fin 3) :
    fderiv ℝ (fun t => (M t *ᵥ A z) i) z x = -(M z *ᵥ A x) i := by
  have da (j : Fin 3) : HasFDerivAt (fun t => A t j)
      ((ContinuousLinearMap.proj j : W →L[ℝ] ℂ).comp (A.restrictScalars ℝ)) z :=
    (ContinuousLinearMap.proj j : W →L[ℝ] ℂ).hasFDerivAt.comp z (A.restrictScalars ℝ).hasFDerivAt
  have D (j : Fin 3) := (hd i j).hasFDerivAt.fun_mul (da j)
  have C (j : Fin 3) := (hd i j).hasFDerivAt.fun_mul (hasFDerivAt_const (A z j) z)
  have hw : (fun t => (M t *ᵥ A t) i) =ᶠ[𝓝 z] fun _ => q i :=
    he.mono fun t h => congrFun h i
  have eq := hw.fderiv_eq (𝕜:=ℝ)
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three] at eq ⊢
  rw [(((D 0).fun_add (D 1)).fun_add (D 2)).fderiv] at eq
  rw [(((C 0).fun_add (C 1)).fun_add (C 2)).fderiv]
  have h := DFunLike.congr_fun eq x
  simp at h ⊢
  linear_combination h

include hf hp he

theorem euler_gamma (x : W) :
    ∀ᶠ t in 𝓝 z, Christoffel (matrix f) t x (A t) = x - A x := by
  filter_upwards [hf,hp,eventually_eventually_nhds.mpr he] with t h₁ h₂ h₃
  exact eq_sub_of_add_eq' (euler_derivative A h₁ h₂ h₃ x)

theorem euler_comm_deriv (x y : W) (i : Fin 3) :
    fderiv ℝ (fun t => Christoffel (matrix f) t y (A z) i) z x =
      -Christoffel (matrix f) z y (A x) i :=
  annihilation (gamma y (matrix f)) A x (y-A y)
    (gamma_diff (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y) (euler_gamma A hf hp he y) i

theorem euler_twice (x y : W) :
    realCov x (matrix f) (realCov y (matrix f) (fun _ => A z)) z =
      -Christoffel (matrix f) z y (A x) + Christoffel (matrix f) z x (y-A y) := by
  have h : realCov y (matrix f) (fun _ => A z) =
      fun t => Christoffel (matrix f) t y (A z) := by
    funext t i
    simp [realCov]
  funext i
  rw [h,realCov,euler_comm_deriv A hf hp he x y i,(euler_gamma A hf hp he y).self_of_nhds]
  rfl

theorem euler_curvature (x y : W) :
    curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y (A z) x = 0 := by
  rw [← real_commutator,euler_twice A hf hp he,euler_twice A hf hp he,sub_eq_zero]
  have sub (u v w : W) : Christoffel (matrix f) z u (v-w) =
      Christoffel (matrix f) z u v - Christoffel (matrix f) z u w :=
    Matrix.mulVec_sub _ _ _
  rw [sub,sub,real_torsion_free (hf.self_of_nhds.of_le (by norm_num)) x y]
  abel

#print axioms euler_curvature
end PolarVolumes.Analytic.Levi.Kaehler

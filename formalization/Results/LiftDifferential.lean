import Results.LiftArea

noncomputable section
namespace PolarVolumes.LocalLift
open Area
open scoped Matrix ContDiff

def realVec (z : Fin 2 → ℂ) (u : Fin 2 × Fin 2) : ℝ :=
  if u.2 = 0 then (z u.1).re else (z u.1).im

def L (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i u => if u.1 = i then realVec z u / 2 else 0

theorem L_action (z h : Fin 2 → ℂ) (i : Fin 2) :
    ((L z) *ᵥ realVec h) i =
      (z i).re * (h i).re / 2 + (z i).im * (h i).im / 2 := by
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    L,realVec] <;> ring

theorem L_mul_transpose (z : Fin 2 → ℂ) :
    L z * (L z)ᵀ = Matrix.diagonal (y z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,L,realVec,y,radius,
      Complex.sq_norm,Complex.normSq_apply] <;> ring

theorem y_expand (z : Fin 2 → ℂ) (i : Fin 2) :
    y z i = ((z i).re*(z i).re + (z i).im*(z i).im) / 4 := by
  rw [y,radius,Complex.sq_norm,Complex.normSq_apply]

theorem y_smooth : ContDiff ℝ ∞ y := by
  apply contDiff_pi.mpr
  intro i
  simp_rw [y_expand]
  let P := (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℝ] ℂ)
  have d : ContDiff ℝ ∞ (fun x : Fin 2 → ℂ => (x i).re) := (Complex.reCLM.comp P).contDiff
  have e : ContDiff ℝ ∞ (fun x : Fin 2 → ℂ => (x i).im) := (Complex.imCLM.comp P).contDiff
  exact ((d.mul d).add (e.mul e)).div_const _

theorem y_derivative (z h : Fin 2 → ℂ) (i : Fin 2) :
    fderiv ℝ y z h i = (z i).re * (h i).re / 2 + (z i).im * (h i).im / 2 := by
  let P := (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℝ] ℂ)
  let R := Complex.reCLM.comp P
  let I := Complex.imCLM.comp P
  have d := (((R.hasFDerivAt (x:=z)).fun_mul R.hasFDerivAt).fun_add
    (I.hasFDerivAt.fun_mul I.hasFDerivAt)).fun_mul (hasFDerivAt_const ((4:ℝ)⁻¹) z)
  have t := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp z
    (y_smooth.differentiable (by simp) z).hasFDerivAt
  have e : (fun t => (R t * R t + I t * I t) * (4:ℝ)⁻¹) =
      (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ) ∘ y := by
    ext t
    simp [y_expand,R,I,P,div_eq_mul_inv]
  rw [e] at d
  have a := DFunLike.congr_fun (t.unique d) h
  simp [R,I,P] at a
  linarith

theorem fderiv_y (z h : Fin 2 → ℂ) : fderiv ℝ y z h = (L z) *ᵥ realVec h := by
  funext i
  rw [L_action,y_derivative]

#print axioms L_mul_transpose
#print axioms fderiv_y
end PolarVolumes.LocalLift
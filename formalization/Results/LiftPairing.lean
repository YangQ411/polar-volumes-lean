import Results.LiftAffine
import Results.LiftDifferential
import Results.LiftMatrix

noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Set Matrix
open scoped Real ContDiff

def axis (u : Fin 2 × Fin 2) : Fin 2 → ℂ :=
  Pi.single u.1 (if u.2 = 0 then 1 else Complex.I)

def baseGrad (F : Plane → ℝ) (t : Plane) : Plane :=
  fun i => fderiv ℝ F t (Pi.single i 1)

def realGrad (G : (Fin 2 → ℂ) → ℝ) (z : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℝ :=
  fun u => fderiv ℝ G z (axis u)

theorem axis_single (u : Fin 2 × Fin 2) :
    realVec (axis u) = Pi.single u 1 := by
  funext v
  obtain ⟨a,b⟩ := u
  obtain ⟨i,j⟩ := v
  fin_cases b <;> fin_cases j <;> by_cases h : i = a <;> simp [axis,realVec,h]

theorem baseGrad_eq (F : Plane → ℝ) (t x : Plane) :
    fderiv ℝ F t x = baseGrad F t ⬝ᵥ x := by
  have he : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  simp only [baseGrad,dotProduct,map_smul,smul_eq_mul,mul_comm]

theorem gradient_lift (F : Plane → ℝ) (z : Fin 2 → ℂ) (hF : DifferentiableAt ℝ F (y z)) :
    realGrad (F ∘ y) z = (L z)ᵀ *ᵥ baseGrad F (y z) := by
  funext u
  rw [realGrad,fderiv_comp z hF (y_smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,fderiv_y,axis_single,baseGrad_eq]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_comm]

def liftedPair (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (F G : (Fin 2 → ℂ) → ℝ) (z : Fin 2 → ℂ) : ℝ :=
  realGrad F z ⬝ᵥ ((block (L z) (S (y z)))⁻¹ *ᵥ realGrad G z)

def basePair (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (F G : Plane → ℝ) (t : Plane) : ℝ :=
  baseGrad F t ⬝ᵥ (((Matrix.diagonal t)⁻¹ + S t)⁻¹ *ᵥ baseGrad G t)

theorem pairing_lift (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (F G : Plane → ℝ) (z : Fin 2 → ℂ)
    (hF : DifferentiableAt ℝ F (y z)) (hG : DifferentiableAt ℝ G (y z))
    (hd : (Matrix.diagonal (y z)).det ≠ 0)
    (hm : ((Matrix.diagonal (y z))⁻¹ + S (y z)).det ≠ 0) :
    liftedPair S (F ∘ y) (G ∘ y) z = basePair S F G (y z) := by
  rw [liftedPair,gradient_lift F z hF,gradient_lift G z hG,
    block_pairing (L z) (S (y z)) (L_mul_transpose z) hd hm]
  rfl

theorem det_ne_ae : ∀ᵐ t : Plane, (Matrix.diagonal t).det ≠ 0 := by
  have h (i : Fin 2) : ∀ᵐ t : Plane, t i ≠ 0 :=
    Measure.ae_eval_ne (fun _ => volume) i 0
  filter_upwards [h 0,h 1] with t h₀ h₁
  rw [det_diagonal,Fin.prod_univ_two]
  exact mul_ne_zero h₀ h₁

theorem pairing_integral (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (F G : Plane → ℝ) {s : Set Plane} (hs : MeasurableSet s)
    (hm : ∀ᵐ t ∂volume.restrict (s ∩ quadrant),
      DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ G t ∧ ((Matrix.diagonal t)⁻¹ + S t).det ≠ 0)
    (hp : AEStronglyMeasurable (basePair S F G) (volume.restrict (s ∩ quadrant))) :
    ∫ z in y ⁻¹' s, liftedPair S (F ∘ y) (G ∘ y) z =
      (4 * π)^2 * ∫ t in s ∩ quadrant, basePair S F G t := by
  rw [← smul_eq_mul,← y_integral hs _ hp]
  apply integral_congr_ae
  have ht : ∀ᵐ t ∂Measure.map y (volume.restrict (y ⁻¹' s)),
      (Matrix.diagonal t).det ≠ 0 ∧ DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ G t ∧
      ((Matrix.diagonal t)⁻¹ + S t).det ≠ 0 := by
    rw [y_restrict hs]
    exact Measure.ae_smul_measure ((ae_restrict_of_ae det_ne_ae).and hm) _
  filter_upwards [ae_of_ae_map y_measurable.aemeasurable ht] with z hz
  exact pairing_lift S F G z hz.2.1 hz.2.2.1 hz.1 hz.2.2.2

#print axioms pairing_integral
end PolarVolumes.LocalLift
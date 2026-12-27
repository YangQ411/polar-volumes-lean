import Results.RadialFlux

noncomputable section
namespace PolarVolumes.LocalLift
open Area Matrix Filter Topology MeasureTheory Set
open scoped ContDiff

variable (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)

theorem inv_transpose_block (z : TwoC) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : (diagonal (y z)).det ≠ 0)
    (hn : ((diagonal (y z))⁻¹ + S).det ≠ 0) :
    (block (L z) S)⁻¹ * (L z)ᵀ =
      (L z)ᵀ * (diagonal (y z))⁻¹ * ((diagonal (y z))⁻¹ + S)⁻¹ := by
  let D := diagonal (y z)
  let N := D⁻¹ + S
  have hB : IsUnit (block (L z) S).det := by
    rw [block_det_interior (L z) S (L_mul_transpose z) hd]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd hn)
  have h : block (L z) S * (L z)ᵀ = (L z)ᵀ * N * D := by
    unfold block N
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc _ (L z), L_mul_transpose,
      Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul_cancel_right D _ (isUnit_iff_ne_zero.mpr hd)]
  have h' : block (L z) S * ((L z)ᵀ * D⁻¹ * N⁻¹) = (L z)ᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,h,Matrix.mul_nonsing_inv_cancel_right D _
      (isUnit_iff_ne_zero.mpr hd), Matrix.mul_nonsing_inv_cancel_right N _ (isUnit_iff_ne_zero.mpr hn)]
  exact (congrArg (fun Q => (block (L z) S)⁻¹ * Q) h'.symm).trans
    (Matrix.nonsing_inv_mul_cancel_left _ _ hB)

theorem coord_inv (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (he : M = (linearPart T)ᵀ * N * linearPart T) :
    linearPart T * M⁻¹ = N⁻¹ * (linearPart T.symm)ᵀ := by
  rw [he,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,linearPart_inv,
    ← Matrix.mul_assoc]
  have e : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => T.apply_symm_apply x
  rw [linearPart,linearPart,← LinearMap.toMatrix'_comp,e,LinearMap.toMatrix'_id,Matrix.one_mul]

def inFrame (G : Plane → Plane) (a : Plane) := T (G (fromCorner T q₀ a))
def radialQuot (G : Plane → Plane) (a : Plane) : Plane := fun i => inFrame T q₀ G a i / a i

theorem nz_coord {a : Plane} (ha : (diagonal a).det ≠ 0) (i : Fin 2) : a i ≠ 0 := by
  rw [det_diagonal] at ha
  exact (Finset.prod_ne_zero_iff.mp ha) i (Finset.mem_univ _)

theorem quot_div (G : Plane → Plane) (z : TwoC)
    (hd : (diagonal (y z)).det ≠ 0)
    (hg : DifferentiableAt ℝ G (liftPoint T q₀ z)) :
    fluxDiv (radialFlux (radialQuot T q₀ G)) z = planarDiv G (liftPoint T q₀ z) := by
  unfold liftPoint at hg ⊢
  have d : DifferentiableAt ℝ (inFrame T q₀ G) (y z) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp _
      (hg.comp (y z) (fromCorner_diff T q₀ (y z)).differentiableAt)
  have df : DifferentiableAt ℝ (radialQuot T q₀ G) (y z) := by
    apply differentiableAt_pi.mpr
    intro i
    have hi : DifferentiableAt ℝ (fun x : Plane => inFrame T q₀ G x i) (y z) :=
      differentiableAt_pi.mp d i
    have hj : DifferentiableAt ℝ (fun x : Plane => x i) (y z) :=
      (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).differentiableAt
    change DifferentiableAt ℝ (fun x : Plane => inFrame T q₀ G x i / x i) (y z)
    simp only [div_eq_mul_inv]
    exact hi.mul ((differentiableAt_inv (nz_coord hd i)).comp (y z) hj)
  have ev : (fun (a : Plane) i => a i * radialQuot T q₀ G a i) =ᶠ[𝓝 (y z)] inFrame T q₀ G := by
    have h : ∀ᶠ a : Plane in 𝓝 (y z), ∀ i, a i ≠ 0 :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (nz_coord hd i)
    filter_upwards [h] with a ha
    funext i
    unfold radialQuot
    field_simp [ha i]
  rw [div_radial _ _ df,← affine_div T q₀ (y z) G hg]
  unfold planarDiv
  rw [ev.fderiv_eq]
  rfl

#print axioms quot_div
end PolarVolumes.LocalLift

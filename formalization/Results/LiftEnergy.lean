import Results.LiftPairing

noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Set Matrix
open scoped Real

variable (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)

def linearPart := LinearMap.toMatrix' T.toLinearMap

theorem linearPart_inv : (linearPart T)⁻¹ = linearPart T.symm := by
  apply inv_eq_left_inv
  have e : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.symm_apply_apply x
  rw [linearPart,linearPart,← LinearMap.toMatrix'_comp,e,LinearMap.toMatrix'_id]

theorem fromCorner_diff (t : Plane) :
    HasFDerivAt (fromCorner T q₀) T.symm.toContinuousLinearEquiv.toContinuousLinearMap t :=
  T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const q₀

theorem corner_lift (z : Fin 2 → ℂ) : corner T q₀ (liftPoint T q₀ z) = y z := by
  simp [corner,liftPoint,fromCorner]

theorem fromCorner_grad (F : Plane → ℝ) (t : Plane)
    (hF : DifferentiableAt ℝ F (fromCorner T q₀ t)) :
    baseGrad (F ∘ fromCorner T q₀) t =
      (linearPart T.symm)ᵀ *ᵥ baseGrad F (fromCorner T q₀ t) := by
  funext i
  rw [baseGrad,fderiv_comp t hF (fromCorner_diff T q₀ t).differentiableAt,
    ContinuousLinearMap.comp_apply,(fromCorner_diff T q₀ t).fderiv,baseGrad_eq]
  simp [linearPart,LinearMap.toMatrix'_apply,Matrix.mulVec,dotProduct,mul_comm]

def qPair (M : Plane → Matrix (Fin 2) (Fin 2) ℝ) (F G : Plane → ℝ) (q : Plane) : ℝ :=
  baseGrad F q ⬝ᵥ ((M q)⁻¹ *ᵥ baseGrad G q)

variable (S M : Plane → Matrix (Fin 2) (Fin 2) ℝ) (F G : Plane → ℝ)

def RegularAt (q : Plane) : Prop :=
  let D := Matrix.diagonal (corner T q₀ q)
  let N := D⁻¹ + S (corner T q₀ q)
  DifferentiableAt ℝ F q ∧ DifferentiableAt ℝ G q ∧
    N.det ≠ 0 ∧ M q = (linearPart T)ᵀ * N * linearPart T

theorem qPair_point (z : Fin 2 → ℂ) (hd : (Matrix.diagonal (y z)).det ≠ 0)
    (h : RegularAt T q₀ S M F G (liftPoint T q₀ z)) :
    liftedPair S (F ∘ liftPoint T q₀) (G ∘ liftPoint T q₀) z =
      qPair M F G (liftPoint T q₀ z) := by
  unfold RegularAt at h
  rw [corner_lift] at h
  obtain ⟨hf,hg,hn,hm⟩ := h
  change liftedPair S ((F ∘ fromCorner T q₀) ∘ y) ((G ∘ fromCorner T q₀) ∘ y) z = _
  have h₁ : DifferentiableAt ℝ F (fromCorner T q₀ (y z)) := hf
  have h₂ : DifferentiableAt ℝ G (fromCorner T q₀ (y z)) := hg
  rw [pairing_lift S _ _ z (h₁.comp _ (fromCorner_diff T q₀ _).differentiableAt)
    (h₂.comp _ (fromCorner_diff T q₀ _).differentiableAt) hd hn,basePair,
    fromCorner_grad T q₀ F _ h₁,fromCorner_grad T q₀ G _ h₂,
    Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,qPair,hm,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    ← Matrix.transpose_nonsing_inv,linearPart_inv,Matrix.mul_assoc]
  rfl

theorem diag_y_ne_ae : ∀ᵐ z : Fin 2 → ℂ, (Matrix.diagonal (y z)).det ≠ 0 := by
  apply ae_of_ae_map y_measurable.aemeasurable (p:=fun t : Plane => (Matrix.diagonal t).det ≠ 0)
  rw [y_push]
  exact Measure.ae_smul_measure (ae_restrict_of_ae det_ne_ae) _

theorem qPair_integral {s : Set Plane} (hs : MeasurableSet s)
    (hm : ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀), RegularAt T q₀ S M F G q)
    (hp : AEStronglyMeasurable (qPair M F G) (volume.restrict (s ∩ sector T q₀))) :
    ∫ z in liftPoint T q₀ ⁻¹' s, liftedPair S (F ∘ liftPoint T q₀) (G ∘ liftPoint T q₀) z =
      areaFactor T * ∫ q in s ∩ sector T q₀, qPair M F G q := by
  rw [← smul_eq_mul,← liftPoint_integral T q₀ hs _ hp]
  apply integral_congr_ae
  filter_upwards [liftPoint_ae T q₀ hs hm,ae_restrict_of_ae diag_y_ne_ae] with z hz h
  exact qPair_point T q₀ S M F G z h hz

#print axioms qPair_point
#print axioms qPair_integral
end PolarVolumes.LocalLift
import Results.RadialPath
import Results.RadialFrame

noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter Topology MeasureTheory Transverse Sublevel Linearization Linearization.Model PolyCore
open scoped Matrix ContDiff
variable (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)
    (S : Plane → Mat) (u : tests)

def smoothFlux (z : TwoC) :=
  (block (L z) (S (y z)))⁻¹ *ᵥ realGrad (u.val ∘ liftPoint T q₀) z

theorem flux_eq (A : Plane → Mat) (z : TwoC)
    (hd : (Matrix.diagonal (y z)).det ≠ 0)
    (hn : ((Matrix.diagonal (y z))⁻¹ + S (y z)).det ≠ 0)
    (he : A (liftPoint T q₀ z) =
      ((linearPart T)ᵀ * ((Matrix.diagonal (y z))⁻¹ + S (y z)) * linearPart T)⁻¹) :
    smoothFlux T q₀ S u z = radialFlux (radialQuot T q₀ (pathFlux A u)) z := by
  let N := (Matrix.diagonal (y z))⁻¹ + S (y z)
  have hq : radialQuot T q₀ (pathFlux A u) (y z) =
      (Matrix.diagonal (y z))⁻¹ *ᵥ (linearPart T *ᵥ pathFlux A u (liftPoint T q₀ z)) := by
    have h : Matrix.diagonal (y z) *ᵥ radialQuot T q₀ (pathFlux A u) (y z) =
        linearPart T *ᵥ pathFlux A u (liftPoint T q₀ z) := by
      rw [linearPart,LinearMap.toMatrix'_mulVec]
      funext i
      rw [Matrix.mulVec_diagonal,radialQuot]
      change y z i * (inFrame T q₀ (pathFlux A u) (y z) i / y z i) =
        inFrame T q₀ (pathFlux A u) (y z) i
      field_simp [nz_coord hd i]
    rw [← h,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  have hu := (tests_smooth u).differentiable (by simp) (fromCorner T q₀ (y z))
  change (block (L z) (S (y z)))⁻¹ *ᵥ realGrad ((u.val ∘ fromCorner T q₀) ∘ y) z = _
  rw [gradient_lift _ _ (hu.comp _ (fromCorner_diff T q₀ _).differentiableAt),
    fromCorner_grad _ _ _ _ hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    inv_transpose_block z _ hd hn,radialFlux,hq,pathFlux,he,
    Matrix.mulVec_mulVec (baseGrad u.val (liftPoint T q₀ z)) _ _,coord_inv T ((linearPart T)ᵀ * N * linearPart T) N rfl]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rfl

theorem flux_div (A : Plane → Mat) (z : TwoC)
    (hd : (Matrix.diagonal (y z)).det ≠ 0)
    (hg : DifferentiableAt ℝ (pathFlux A u) (liftPoint T q₀ z))
    (he : ∀ᶠ w in 𝓝 z, ((Matrix.diagonal (y w))⁻¹ + S (y w)).det ≠ 0 ∧
      A (liftPoint T q₀ w) =
      ((linearPart T)ᵀ * ((Matrix.diagonal (y w))⁻¹ + S (y w)) * linearPart T)⁻¹) :
    fluxDiv (smoothFlux T q₀ S u) z = planarDiv (pathFlux A u) (liftPoint T q₀ z) := by
  have h : ∀ᶠ w in 𝓝 z, (Matrix.diagonal (y w)).det ≠ 0 := by
    simp only [Matrix.det_diagonal,Fin.prod_univ_two] at hd ⊢
    exact (((continuous_apply 0).comp y_smooth.continuous).mul
      ((continuous_apply 1).comp y_smooth.continuous)).continuousAt.eventually_ne hd
  rw [← quot_div T q₀ _ z hd hg]
  unfold fluxDiv
  apply Finset.sum_congr rfl
  intro i _
  have eve : (fun a => smoothFlux T q₀ S u a i) =ᶠ[𝓝 z]
      (fun a => radialFlux (radialQuot T q₀ (pathFlux A u)) a i) := by
    filter_upwards [h,he] with w hw hh using congrFun (flux_eq T q₀ S u A w hw hh.1 hh.2) i
  rw [realGrad,eve.fderiv_eq]
  rfl

#print axioms flux_div
end PolarVolumes.LocalLift

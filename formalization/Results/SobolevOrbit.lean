import Results.SobolevMass
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)


def rotate (phase z : Z) : Z := fun i => phase i * z i

theorem lift_rotate (phase : Z) (hphase : ∀ i, ‖phase i‖ = 1) (z : Z) :
    liftPoint T q₀ (rotate phase z) = liftPoint T q₀ z := by
  have he : y (rotate phase z) = y z := by
    funext i
    simp [y,radius,rotate,norm_mul,hphase]
  unfold liftPoint
  rw [he]

theorem rotate_domain (phase : Z) (hphase : ∀ i, ‖phase i‖ = 1) (z : Z) :
    rotate phase z ∈ domain T q₀ s ↔ z ∈ domain T q₀ s := by
  change liftPoint T q₀ (rotate phase z) ∈ s ↔ liftPoint T q₀ z ∈ s
  rw [lift_rotate T q₀ phase hphase]

theorem compatible_representatives (f : Model.L K ℝ) :
    ∃ r : Z → ℝ, ⇑(pull T q₀ hs hK f) =ᵐ[volume.restrict (domain T q₀ s)] r ∧
      (∀ phase : Z, (∀ i, ‖phase i‖ = 1) → ∀ z, r (rotate phase z) = r z) ∧
      (∀ (U : Plane ≃ₗ[ℝ] Plane) (q₁ : Plane) (s' : Set Plane)
        (hs' : IsOpen s') (hK' : s' ∩ sector U q₁ ⊆ K),
        ∃ r' : Z → ℝ, ⇑(pull U q₁ hs' hK' f) =ᵐ[volume.restrict (domain U q₁ s')] r' ∧
          ∀ z w, liftPoint T q₀ z = liftPoint U q₁ w → r z = r' w) := by
  refine ⟨⇑f ∘ liftPoint T q₀,pull_value T q₀ hs hK f,?_,?_⟩
  · exact fun phase hphase z => congrArg (⇑f) (lift_rotate T q₀ phase hphase z)
  intro U q₁ s' hs' hK'
  exact ⟨⇑f ∘ liftPoint U q₁,pull_value U q₁ hs' hK' f,fun _ _ eq => congrArg (⇑f) eq⟩

#print axioms rotate_domain
#print axioms compatible_representatives
end PolarVolumes.LocalLift.Sobolev
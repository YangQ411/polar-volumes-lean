import Results.CWeakMass
import Results.CAtlasAffine
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open Filter Set MeasureTheory Metric
open scoped Topology
set_option maxHeartbeats 900000
variable {S : M} {ρ : ℝ} {x₀ : E} {α B : ℝ} {V : Set Z}

lemma back_deriv (x₀ : E) (S : M) (ρ : ℝ) (x : Z) :
    HasFDerivAt (back x₀ S ρ) (DF S⁻¹ ρ⁻¹) x := by
  have h : HasFDerivAt (inv x₀ S ρ) (ρ⁻¹ • lin S⁻¹) (fourEquiv x) := by
    have e := ((lin S⁻¹).hasFDerivAt.comp (fourEquiv x)
      ((hasFDerivAt_id (𝕜:=ℝ) (fourEquiv x)).sub_const x₀)).const_smul ρ⁻¹
    rw [ContinuousLinearMap.comp_id] at e
    exact e
  exact fourEquiv.symm.hasFDerivAt.comp x (h.comp x fourEquiv.hasFDerivAt)

lemma original_open (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V) (x₀ : E) :
    IsOpen (F x₀ S ρ '' V) := by
  rw [show F x₀ S ρ '' V = back x₀ S ρ ⁻¹' V from by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rwa [mem_preimage,F_left hs hρ x₀ z]
    · exact fun hx => ⟨_,hx,F_right hs hρ x₀ x⟩]
  exact ho.preimage (back_smooth _ _ _).continuous

theorem reverse_jet {w u : Z → ℝ} (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V)
    (ha : 0 < α) (hB : 0 ≤ B) (hu : Jet V α B u)
    (hw : u =ᵐ[volume.restrict V] w ∘ F x₀ S ρ) :
    Jet (F x₀ S ρ '' V) α (B * affineFactor α ‖DF S⁻¹ ρ⁻¹‖) (u ∘ back x₀ S ρ) ∧
    u ∘ back x₀ S ρ =ᵐ[volume.restrict (F x₀ S ρ '' V)] w := by
  constructor
  · have e : F x₀ S ρ '' V = back x₀ S ρ ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        rwa [mem_preimage,F_left hs hρ x₀ z]
      · exact fun hx => ⟨_,hx,F_right hs hρ x₀ x⟩
    rw [e]
    exact hu.affine ho (back_deriv x₀ S ρ) ha hB
  change ∀ᵐ z ∂volume.restrict (F x₀ S ρ '' V), (u ∘ back x₀ S ρ) z = w z
  rw [ae_iff,Measure.restrict_apply' (original_open hs hρ ho x₀).measurableSet]
  have h : ∀ᵐ z ∂volume.restrict V, u z = w (F x₀ S ρ z) := hw
  rw [ae_iff,Measure.restrict_apply' ho.measurableSet] at h
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((F_smooth x₀ S ρ).differentiable (by simp)).differentiableOn h)
  rintro x ⟨hx,y,hy,rfl⟩
  refine ⟨y,⟨?_,hy⟩,rfl⟩
  change ¬ (u y = _)
  intro he
  exact hx (by change u (back x₀ S ρ (F x₀ S ρ y)) = _;rw [F_left hs hρ x₀ y,he])

#print axioms reverse_jet
end PolarVolumes.Schauder.Newton.Affine
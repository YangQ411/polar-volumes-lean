import Results.NormalizeWeak
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter Matrix MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {S : M} {ρ : ℝ} {x₀ : E} {D : Set E}

/-- The weak divergence equation tested on the affine image, with an arbitrary
shift. Both the mass term and the scalar correction acquire the same factor. -/
theorem weak_rescale (hs : S.PosDef) (hρ : 0 < ρ) (hD : MeasurableSet D)
    (a : E → M) (u : E → ℝ) (U : E → Vect) (g : E → ℝ) (r d : ℝ)
    (hw : ∀ ψ, TestOn (T x₀ S ρ '' D) ψ →
      (∫ y in T x₀ S ρ '' D, grad ψ y ⬝ᵥ (a y *ᵥ U y)) =
        ∫ y in T x₀ S ρ '' D, ψ y * (r * u y - (g y + d))) :
    ∀ ψ, TestOn D ψ →
      (∫ x in D, grad ψ x ⬝ᵥ ((1 + adjusted a x₀ S (ρ • x)) *ᵥ pull S ρ (U (T x₀ S ρ x)))) =
        ∫ x in D, ψ x * (ρ^2 * r * u (T x₀ S ρ x) - ρ^2 * (g (T x₀ S ρ x) + d)) := by
  intro ψ hψ
  have hd := hs.det_pos
  have eq := hw _ (push_test hs hρ x₀ hψ)
  rw [integral hs x₀ hρ hD,integral hs x₀ hρ hD] at eq
  have he := mul_left_cancel₀ (by positivity : ρ^4 * S.det ≠ 0) eq
  have e := congrArg (fun t : ℝ => ρ^2 * t) he
  rw [← integral_const_mul,← integral_const_mul] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · apply setIntegral_congr_fun hD
    intro x _
    dsimp only
    rw [test_grad hs hρ x₀ x hψ.smooth,adjusted,add_sub_cancel, pair hs]
    rfl
  · apply setIntegral_congr_fun hD
    intro x _
    dsimp only
    rw [Function.comp_apply,inv_T hs hρ]
    ring

theorem weak_gradient (hs : S.PosDef) (hρ : 0 < ρ) (hD : MeasurableSet D)
    (u : E → ℝ) (U : E → Vect)
    (hw : ∀ ψ, TestOn (T x₀ S ρ '' D) ψ → ∀ v : Vect,
      (∫ y in T x₀ S ρ '' D, (v ⬝ᵥ U y) * ψ y) =
        -(∫ y in T x₀ S ρ '' D, u y * (v ⬝ᵥ grad ψ y))) :
    ∀ ψ, TestOn D ψ → ∀ i,
      (∫ x in D, pull S ρ (U (T x₀ S ρ x)) i * ψ x) =
        -(∫ x in D, u (T x₀ S ρ x) * grad ψ x i) := by
  intro ψ hψ i
  have hd := hs.det_pos
  let v : Vect := ρ • Sᵀ i
  have hp (b : Vect) : pull S ρ b i = v ⬝ᵥ b := by
    rw [show v = ρ • Sᵀ i from rfl,smul_dotProduct]
    rfl
  have eq := hw _ (push_test hs hρ x₀ hψ) v
  rw [integral hs x₀ hρ hD,integral hs x₀ hρ hD,← mul_neg] at eq
  have he := mul_left_cancel₀ (by positivity : ρ^4 * S.det ≠ 0) eq
  refine Eq.trans ?_ (Eq.trans he ?_)
  · apply setIntegral_congr_fun hD
    intro x _
    dsimp only
    rw [hp,Function.comp_apply,inv_T hs hρ]
  · apply congrArg Neg.neg
    apply setIntegral_congr_fun hD
    intro x _
    dsimp only
    rw [test_grad hs hρ x₀ x hψ.smooth,hp]

#print axioms weak_gradient
#print axioms weak_rescale
end PolarVolumes.Schauder.Newton.Affine
import Results.NormalizeCoeff
import Results.NormalizeSource
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 750000

variable {α : ℝ} {a : E → M} {x₀ : E} {U : Set E}

theorem normalized_general {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e₀ : W →L[ℝ] ℝ) (e₁ : Fin 4 → W →L[ℝ] ℝ) (e₂ : Fin 4 → Fin 4 → W →L[ℝ] ℝ)
    (J : (E → ℝ) → E → W)
    (solver : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (A : E → W →L[ℝ] ℝ) (f : E → ℝ) {M : ℝ},
      LocalCoeff (V:=W) A α δ → 0 ≤ M → LocalBound f α M →
      ∃ u : E → ℝ, Jet univ α (M*C) u ∧ ∀ x ∈ ball (0:E) (1/8),
        lap u x + A x (J u x) = f x)
     (ha : smooth a x₀) (hp : (a x₀).PosDef) (hu : U ∈ 𝓝 x₀)
    (hα : 0 < α) (hl : α < 1) (r : ℝ) :
    ∃ (S : M) (C : ℝ), S.PosDef ∧ S * S = a x₀ ∧ (S⁻¹).PosDef ∧
      S⁻¹ * a x₀ * S⁻¹ = 1 ∧ 0 < C ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ),
        (∀ x : E, ‖x‖ ≤ 1/4 → T x₀ S ρ x ∈ U) ∧
        0 < LinearMap.det (ρ • (lin S).toLinearMap) ∧
        ∀ (g : E → ℝ) (d N : ℝ), 0 ≤ N → Bound U α N g →
          ∃ u : E → ℝ, Jet univ α (ρ^2 * (N + |d|) * C) u ∧
            ∀ x ∈ ball (0:E) (1/8), lap u x +
              compose (adjusted a x₀ S) r e₀ e₁ e₂ (shrink ρ x) (J u x) =
                ρ^2 * (g (T x₀ S ρ x) + d) := by
  obtain ⟨S,hS,hSq,hI,he,hd⟩ := root (a x₀) hp
  obtain ⟨δ,C,hδ,hC,h⟩ := solver
  have hs := family_clm _ r e₀ e₁ e₂ (adjusted_smooth ha S) (adjusted_zero he) hα hl hδ
  refine ⟨S,C,hS,hSq,hI,he,hC,?_⟩
  filter_upwards [hs,small_affine x₀ S hu,self_mem_nhdsWithin] with ρ hb ht (hρ : 0 < ρ)
  refine ⟨ht.1,by rw [jac]; positivity,?_⟩
  intro g d N hn hg
  exact h (fun x => compose (adjusted a x₀ S) r e₀ e₁ e₂ (shrink ρ x))
    (fun x => ρ^2*(g (T x₀ S ρ x)+d)) (M:=ρ^2*(N+|d|)) hb (by positivity) (forcing hα hn hg d ρ _ ht.1 ht.2)

#print axioms normalized_general

end PolarVolumes.Schauder.Newton.Affine
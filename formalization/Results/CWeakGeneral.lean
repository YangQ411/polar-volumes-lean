import Results.CWeakSection
import Results.CTestLift
import Results.CTestLimit
import Results.CTestRadial
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

open Transverse Input Sublevel Linearization Linearization.Model
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

/-- Test the energy graph against arbitrary compact smooth tests in the lifted chart. -/
theorem general_lift (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z))
    (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (S : Plane → Mat₂)
    {s : Set Plane} (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ body v z)
    (hK' : body v z ∩ s ⊆ sector T q₀) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    (∀ q ∈ s ∩ sector T q₀, q ∈ interior (body v z) →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T) →
    IsCompact (closure (domain T q₀ s)) →
    ∀ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
    (∀ q ∈ interior (body v z), ∀ α, ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α) →
    ∀ {a : ℝ}, 0 < a →
    (∀ w ∈ domain T q₀ s, ∀ p : Idx → ℝ,
      a * (p ⬝ᵥ p) ≤ p ⬝ᵥ (inverseBlock S w *ᵥ p)) →
    SmoothCoeff (closure (domain T q₀ s)) (inverseBlock S) →
    ∀ {x : space hk W hw} {G : Model.L (body v z) ℝ}, WeakGraph hk W hw x G →
    ∃ (u : ℕ → tests) (g : Idx → Scalar (domain T q₀ s)),
      ApproxJet (domain T q₀ s) (fun n => (u n).val ∘ liftPoint T q₀)
        (⇑(pull T q₀ hs hK (J hk W hw x))) (fun i => ⇑(g i)) ∧
      WeakFirst (pull T q₀ hs hK (J hk W hw x)) g ∧
      WeakDiv (inverseBlock S) g (pull T q₀ hs hK G) := by
  intro U hN hcompact W hw hf a ha hel hc x G hx
  have hc' : SmoothCoeff (domain T q₀ s) (inverseBlock S) :=
    fun w h => hc w (subset_closure h)
  obtain ⟨u,g,hu,hg,ht⟩ := supported_lift U T q₀ S hs hK hK' hN hk W hw hf ha hel hc' hx
  refine ⟨u,g,hu,hg,reduce hs hc' hu
    (fun n => radial_divergence height hv h k dh dk hd hk T q₀ S hs hK hN (u n))
    (pull_value T q₀ hs hK G) ?_⟩
  intro θ hθ
  obtain ⟨ψ,e,hm,hj,hp⟩ := supported_family hs hcompact hθ
  rw [← e]
  apply supported_limit (domain_open T q₀ hs) hcompact hc hm.continuousOn hj
  intro t ht'
  obtain ⟨φ,hφ,hφ',eφ⟩ := hp t ht'
  rw [← eφ]
  exact ht φ hφ hφ'

#print axioms general_lift
end PolarVolumes.LocalLift.Sobolev.Rotation
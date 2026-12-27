import Results.CWeakFamily
import Results.CWeakReduce
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

variable {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {s : Set Plane} {θ : Z → ℝ}

open Linearization.Model

lemma lift_test (hk : IsCompact (closure (domain T q₀ s))) {φ : tests}
    (hp : tsupport φ.val ⊆ s) : Test (domain T q₀ s) (φ.val ∘ liftPoint T q₀) := by
  have h : tsupport (φ.val ∘ liftPoint T q₀) ⊆ domain T q₀ s := by
    refine Set.Subset.trans (b:=liftPoint T q₀ ⁻¹' tsupport φ.val) ?_ (Set.preimage_mono hp)
    apply closure_minimal _ ((isClosed_tsupport _).preimage (lift_smooth T q₀).continuous)
    intro z hz
    exact subset_tsupport _ hz
  exact ⟨(tests_smooth φ).comp (lift_smooth T q₀),
    hk.of_isClosed_subset (isClosed_tsupport _) (h.trans subset_closure),h⟩

lemma lifted_family {χ : Plane → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ s)
    {f : Axis.XY → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Axis.parity f)
    (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∃ φ : tests, tsupport φ.val ⊆ s ∧
      φ.val ∘ liftPoint T q₀ = family (χ ∘ liftPoint T q₀) f δ := by
  refine ⟨⟨fun q => χ q * Axis.test f δ (coords T q₀ q),
    hc.mul ((Axis.test_smooth hf hp hd).comp (coords_smooth T q₀))⟩,?_,?_⟩
  · exact tsupport_mul_subset_left.trans hs
  funext z
  change χ (liftPoint T q₀ z) * Axis.test f δ (coords T q₀ (liftPoint T q₀ z)) = _
  rw [coords_eq,(show Axis.test f δ (axes z) = Axis.down f (loc δ z) from
    congrArg Prod.fst (Axis.test_pair hf hp hd _ (axes_closed z)))]
  rfl

theorem supported_family (hs : IsOpen s) (hk : IsCompact (closure (domain T q₀ s)))
    (ht : Test (domain T q₀ s) θ) :
    ∃ ψ : ℝ → Z → ℝ, ψ 0 = avg θ ∧ Continuous (Function.uncurry ψ) ∧
      (∀ i, ContinuousOn (fun w : ℝ × Z => realGrad (ψ w.1) w.2 i)
        ((Icc (0:ℝ) 1) ×ˢ closure (domain T q₀ s))) ∧
      ∀ δ, 0 < δ → ∃ φ : tests, tsupport φ.val ⊆ s ∧
        Test (domain T q₀ s) (φ.val ∘ liftPoint T q₀) ∧ φ.val ∘ liftPoint T q₀ = ψ δ := by
  obtain ⟨χ,hc,hχ,he⟩ := cutoff hs ht
  have hf := (avg_smooth ht.smooth).comp embed_smooth
  have hd := hc.comp (lift_smooth T q₀)
  refine ⟨family (χ ∘ liftPoint T q₀) (avg θ ∘ embed),?_,family_cont hd hf,
    fun i => family_grad hd hf (even_axes θ) i _,?_⟩
  · funext z
    have eq : loc 0 z = axes z := zero_add _
    rw [family,eq,recover,Function.comp_apply,he]
  intro δ hδ
  obtain ⟨φ,hp,eq⟩ := lifted_family hc hχ hf (even_axes θ) T q₀ hδ
  exact ⟨φ,hp,lift_test hk hp,eq⟩

#print axioms supported_family
end PolarVolumes.LocalLift.Sobolev.Rotation
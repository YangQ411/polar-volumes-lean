import Results.CTestData
import Results.CWeakGeneral
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix
open Transverse Input Sublevel
open PentagonToric (Vec)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 7000


variable {φ₀ : Plane → ℝ} {p₀ : Plane → Plane} {t : ℝ} {ι : Type} [Fintype ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)

/-- Every weak datum in an actual labelled energy graph has a lifted
first jet and unrestricted weak divergence on each admissible chart. -/
theorem labelled_weak_lift (hk : IsCompact (body v z))
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ α,
      ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    ∀ r, AllWeakChartLifts U r hk W hw := by
  intro U r x g d hx T q₀ s S hs hK hK' hN hcompact a ha hel hc
  have hf' (q) (hq : q ∈ interior (body v z)) (α : DualPlane) :
      ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α := by
    change _ = cotNorm (fderiv ℝ (Weight.grad v F z k) q) α
    rw [Weight.hessian v F z k hv dk q hq,hf q hq]
  obtain ⟨u,p,hu,hp,hG⟩ := Rotation.general_lift height hv h k dh dk hd hk
    T q₀ S hs hK hK' hN hcompact W hw hf' ha hel hc (weak_source hk W hw hx)
  exact ⟨_,_,p,source_value T q₀ hs hK hk g (J hk W hw x) r d,hu,hp,hG⟩

variable [Nonempty ι] (T : PathData (body v z) φ₀ p₀)

/-- Path I includes both endpoints. The factor belongs to the actual
normalized inverse. The chart statement also applies to arbitrary weak
inputs of its energy equation, with no normalization assumption on them. -/
theorem path_I_inverse_lift (hz : z ∈ interior F.body)
    (ht : t ∈ Icc (0:ℝ) 1) (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    First φ₀ U.q p₀ t c → Normalized f φ₀ p₀ →
    (t = 1 → c = 0 ∧ Equation f φ₀ U.q p₀ 0 0) ∧
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ),
      (∀ q ∈ interior (body v z), ∀ α,
        ‖W q α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) q) α) ∧
      AllWeakChartLifts U 0 T.target.compact W hw ∧
      (∀ u : tests, m (test (A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (U.q x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      ∃ (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ)
        (M : ℝ), 0 < M ∧ ∀ g b', ‖R (g,b')‖ ≤ M * max ‖g‖ ‖b'‖ ∧
          (R (g,b')).2 = -⟪g,j e⟫ / ‖j e‖^2 ∧
          (∀ x, x = R (g,b') ↔ m x.1 = b' ∧
            ∀ y, -energy j x.1 y - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫) ∧
          WeakChartLift U 0 (R (g,b')).2 g (j (R (g,b')).1) := by
  intro U f eq hn
  obtain ⟨hend,W,hw,m,hf,_,hm,hval,R,M,hM,hR⟩ :=
    path_one_inverse height hv hz T h k dh dk hd ht b c eq hn
  have hall := labelled_weak_lift height hv h k dh dk hd T.target.compact W hw hf 0
  refine ⟨hend,W,hw,m,hf,hall,hm,hval,R,M,hM,?_⟩
  intro g b'
  obtain ⟨hbound,hmean,he⟩ := hR g b'
  refine ⟨hbound,hmean,he,hall _ g _ ?_⟩
  simpa only [zero_mul,add_zero] using ((he _).mp rfl).2

#print axioms labelled_weak_lift
#print axioms path_I_inverse_lift
end PolarVolumes.LocalLift.Sobolev

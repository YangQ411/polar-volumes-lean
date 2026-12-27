import Results.ZeroShiftInverse
noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1200000 in
theorem path_one_inverse (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (ht : t ∈ Icc (0:ℝ) 1) (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    let p := U.q
    First φ₀ p p₀ t c → Normalized f φ₀ p₀ →
    (t = 1 → c = 0 ∧ Equation f φ₀ p p₀ 0 0) ∧
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ),
      (∀ y ∈ interior (body v z), ∀ α,
        ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) ∧
      (ContDiff ℝ ∞ f → ∀ x (α : DualPlane), ‖W (p x) α‖^2 = Q f x (fun i => α (Gap.e i))) ∧
      (∀ u : tests, m (test (A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (p x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      ∃ (R : L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ) (M : ℝ), 0 < M ∧
        ∀ g b', ‖R (g,b')‖ ≤ M * max ‖g‖ ‖b'‖ ∧
          (R (g,b')).2 = -⟪g,j e⟫ / ‖j e‖^2 ∧
          ∀ x, x = R (g,b') ↔ m x.1 = b' ∧
            ∀ y, -energy j x.1 y - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫ := by
  intro U f p eq norm
  have pr : Primal (body v z) f p := U.primal.shift b
  refine ⟨fun h1 => T.join c f p pr (h1 ▸ eq),?_⟩
  have hs (y) (hy : y ∈ body v z) : ContinuousAt (fderiv ℝ k) y :=
    (dk y hy).continuousAt_fderiv (by simp)
  have he := Weight.axes v F z h k hv dh dk hd height T.target.compact
  obtain ⟨W,hw,hf⟩ := labelled_weight hv (fderiv ℝ k) hs hd he
  obtain ⟨_,D,_,ctrl⟩ := T.first
  have hc := ctrl t c f p ht pr eq norm
  obtain ⟨m,hval,hm,hrep⟩ := reference_mean T.target pr T.reference
    (D:=2*D) (fun x => (hc.2 x).2.1) W hw
  exact ⟨W,hw,m,hf,fun hφ => path_factor height hv h k dh dk hd T.target.compact hf hφ pr.directional,
    hrep,hval,zero_inverse height hv hz T.target.compact (fderiv ℝ k) hs hd he W hw hf m hm⟩

#print axioms path_one_inverse
end PolarVolumes.Linearization.Model
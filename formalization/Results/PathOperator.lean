import Results.ReferenceMean
import Results.LabelledInverse
import Results.WeightCorrection

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse Input Sublevel Gap Label
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane} {t : ℝ}

set_option maxHeartbeats 1000000 in
theorem path_operator (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (ht : t ∈ Ioo (0:ℝ) 1) (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    let p := U.q
    let φ := fun x => f x - c/(3*t)
    Equation f φ₀ p p₀ t c → Normalized f φ₀ p₀ →
    ContDiff ℝ ∞ φ → Gap.Positive φ → ContDiff ℝ ∞ φ₀ → Gap.Positive φ₀ →
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ),
      (∀ y ∈ interior (body v z), ∀ α,
        ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) ∧
      (∀ u : tests, m (test (A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (p x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      (SmoothRegularity (J T.target.compact W hw) (body v z) φ p
        (smoothCore T.target.compact W hw) (rep T.target.compact W hw) →
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      ∃ (R : L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ) (M : ℝ), 0 < M ∧
        ∀ g b', ‖R (g,b')‖ ≤ M * max ‖g‖ ‖b'‖ ∧
          ∀ x, x = R (g,b') ↔ m x.1 = b' ∧
            ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫) := by
  intro U f p φ eq norm hφ hp h₀ hp₀
  have pr : Primal (body v z) f p := U.primal.shift b
  have P := at_time T.target pr T.reference ht eq
  obtain ⟨W,hw,hf,sol⟩ := labelled_inverse height hv hz P ht.1 hφ hp h₀ hp₀
    (fderiv ℝ k) (fun y hy => (dk y hy).continuousAt_fderiv (by simp)) hd
      (Weight.axes v F z h k hv dh dk hd height T.target.compact)
  obtain ⟨M,D,ctrl⟩ := T.second t ht.1
  have hc := ctrl t c f p ⟨le_rfl,ht.2⟩ pr eq norm
  obtain ⟨m,hval,hm,hrep⟩ := reference_mean T.target pr T.reference
    (D:=2*D) (fun x => (hc.2 x).2.1) W hw
  exact ⟨W,hw,m,hf,hrep,hval,sol m hm⟩

#print axioms path_operator
end PolarVolumes.Linearization.Model

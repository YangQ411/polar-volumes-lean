import Results.WeakExclusionPath
import Results.OperatorGraphSmooth

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1200000 in
/-- For good data at a positive intermediate time, the actual smooth
operator and its weak identity exist. Its shifted range density suffices
both for graph approximation and for the augmented weak inverse. -/
theorem path_operator_dense (height : ∀ i, (v i).2.2 = 1)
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
      (∀ x (α : DualPlane), ‖W (p x) α‖^2 = Q φ x (fun i => α (Gap.e i))) ∧
      (∀ u : tests, m (test (A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (p x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      ∃ D : tests → L (body v z) ℝ, PullbackOperator (body v z) φ p D ∧
      TestGraph T.target.compact W hw D ∧
      (Approximation T.target.compact W hw D ↔ DenseRange (fun u => A T.target.compact u - D u)) ∧
      (DenseRange (fun u => A T.target.compact u - D u) →
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      (∀ x, (∀ y, energy j x y = 3*t * ⟪j x,j y⟫) → x = 0) ∧
      ∃ (R : L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ) (M : ℝ), 0 < M ∧
        ∀ g b', ‖R (g,b')‖ ≤ M * max ‖g‖ ‖b'‖ ∧
          ∀ x, x = R (g,b') ↔ m x.1 = b' ∧
            ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫) := by
  intro U f p φ eq norm hφ hp h₀ hp₀
  have pr : Primal (body v z) f p := U.primal.shift b
  have P := at_time T.target pr T.reference ht eq
  obtain ⟨W,hw,m,hf,hW,hrep,hval,solve⟩ :=
    path_operator_approx height hv hz T h k dh dk hd ht b c eq norm hφ hp h₀ hp₀
  obtain ⟨D,hD,hs⟩ := smooth_operator P hφ hp h₀ W hw hW
  have he := approximation_iff_dense T.target.compact W hw D hs
  exact ⟨W,hw,m,hf,hW,hrep,hval,D,hD,hs,he,fun hr => solve D hD (he.mpr hr)⟩

#print axioms path_operator_dense
end PolarVolumes.Linearization.Model

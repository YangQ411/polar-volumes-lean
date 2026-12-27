import Results.WeakExclusionInverse
import Results.WeakRemainder

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- The actual path remainder yields weak exclusion once the operator
approximation is available. No smooth representative of x is used. -/
theorem path_excludes (P : AtTime K φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (W : Plane → DualPlane →L[ℝ] B) (hw : Continuous W)
    (hW : ∀ x (α : DualPlane), ‖W (p x) α‖^2 = Q φ x (fun i => α (Gap.e i)))
    {D : tests → L K ℝ} (hD : PullbackOperator K φ p D)
    (ha : Approximation P.compact W hw D)
    (x : space P.compact W hw)
    (hx : ∀ y, energy (J P.compact W hw) x y =
      3*t * ⟪J P.compact W hw x,J P.compact W hw y⟫) : x = 0 :=
  approximation_excludes P.compact W hw (by positivity : 0 < 3*t) ha
    (Eventually.of_forall (penalty_pos P hφ hp h₀ hp₀))
    (path_remainder P hφ hp h₀ hp₀ W hw hW hD) x hx

theorem path_inverse_of_approximation (P : AtTime K φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (W : Plane → DualPlane →L[ℝ] B) (hw : Continuous W)
    (hW : ∀ x (α : DualPlane), ‖W (p x) α‖^2 = Q φ x (fun i => α (Gap.e i)))
    (m : space P.compact W hw →L[ℝ] ℝ) (me : m (unitTest P.compact W hw) ≠ 0)
    (hc : IsCompactOperator (J P.compact W hw))
    {D : tests → L K ℝ} (hD : PullbackOperator K φ p D)
    (ha : Approximation P.compact W hw D) :
    let j := J P.compact W hw
    let e := unitTest P.compact W hw
    ∃ (R : L K ℝ × ℝ →L[ℝ] space P.compact W hw × ℝ) (M : ℝ), 0 < M ∧
      ∀ g b, ‖R (g,b)‖ ≤ M * max ‖g‖ ‖b‖ ∧
        ∀ x, x = R (g,b) ↔ m x.1 = b ∧
          ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫ :=
  inverse_from_approximation P.compact W hw m me hc (by positivity : 0 < 3*t) ha
    (Eventually.of_forall (penalty_pos P hφ hp h₀ hp₀))
    (path_remainder P hφ hp h₀ hp₀ W hw hW hD)

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1200000 in
/-- The original intermediate path data supply the factor, compactness and
the prescribed normalization. The remaining analytic input is explicitly
the common graph approximation for an operator with the stated pullback. -/
theorem path_operator_approx (height : ∀ i, (v i).2.2 = 1)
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
      ∀ D : tests → L (body v z) ℝ, PullbackOperator (body v z) φ p D →
      Approximation T.target.compact W hw D →
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      (∀ x, (∀ y, energy j x y = 3*t * ⟪j x,j y⟫) → x = 0) ∧
      ∃ (R : L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ) (M : ℝ), 0 < M ∧
        ∀ g b', ‖R (g,b')‖ ≤ M * max ‖g‖ ‖b'‖ ∧
          ∀ x, x = R (g,b') ↔ m x.1 = b' ∧
            ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫ := by
  intro U f p φ eq norm hφ hp h₀ hp₀
  have pr : Primal (body v z) f p := U.primal.shift b
  have P := at_time T.target pr T.reference ht eq
  have hs (y) (hy : y ∈ body v z) : ContinuousAt (fderiv ℝ k) y :=
    (dk y hy).continuousAt_fderiv (by simp)
  have he := Weight.axes v F z h k hv dh dk hd height T.target.compact
  obtain ⟨W,hw,hf⟩ := labelled_weight hv (fderiv ℝ k) hs hd he
  have hW := path_factor height hv h k dh dk hd T.target.compact hf hφ P.grad
  have hc := labelled_compact height hv hz T.target.compact (fderiv ℝ k) hs hd he W hw hf
  obtain ⟨M,D,ctrl⟩ := T.second t ht.1
  have hg := ctrl t c f p ⟨le_rfl,ht.2⟩ pr eq norm
  obtain ⟨m,hval,hm,hrep⟩ := reference_mean T.target pr T.reference
    (D:=2*D) (fun x => (hg.2 x).2.1) W hw
  refine ⟨W,hw,m,hf,hW,hrep,hval,?_⟩
  intro op hop ha
  exact ⟨path_excludes P ht.1 hφ hp h₀ hp₀ W hw hW hop ha,
    path_inverse_of_approximation P ht.1 hφ hp h₀ hp₀ W hw hW m hm hc hop ha⟩

#print axioms path_excludes
#print axioms path_inverse_of_approximation
#print axioms path_operator_approx
end PolarVolumes.Linearization.Model

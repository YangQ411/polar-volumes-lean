import Results.WeakExclusionFactor
import Results.WeakExclusion

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

/-- Construct the continuous metric factor before any inverse assertion.
The smooth correction will supply the entry hypotheses via Weight.axes. -/
theorem labelled_weight
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (S : Plane → Label.End2)
    (hc : ∀ y ∈ body v z, ContinuousAt S y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z S y)
    (he : ∀ y ∈ interior (body v z), let G := Weight.M v F z S y
      G e₀ 1 = G e₁ 0 ∧ 0 < G e₀ 0 ∧ 0 < G e₁ 1) :
    ∃ W : Plane → DualPlane →L[ℝ] ℂ, Continuous W ∧
      ∀ y ∈ interior (body v z), ∀ α, ‖W y α‖^2 = cotNorm (Weight.M v F z S y) α := by
  obtain ⟨a,b,c,ha,hb,hc',inv⟩ := Weight.entries v F z S hv hc hd
  refine ⟨factor a b c, factor_continuous a b c ha hb hc', ?_⟩
  intro y hy α
  obtain ⟨h1,h2,h3⟩ := he y hy
  exact square_root a b c y α _ (Weight.det_pos v F z S hv hd y hy) h1 h2 h3 (inv y hy)

set_option maxHeartbeats 1000000 in
/-- Compactness holds for every continuous realization of this norm. -/
theorem labelled_compact (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hk : IsCompact (body v z))
    (S : Plane → Label.End2)
    (hc : ∀ y ∈ body v z, ContinuousAt S y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z S y)
    (he : ∀ y ∈ interior (body v z), let G := Weight.M v F z S y
      G e₀ 1 = G e₁ 0 ∧ 0 < G e₀ 0 ∧ 0 < G e₁ 1)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ α,
      ‖W y α‖^2 = cotNorm (Weight.M v F z S y) α) :
    IsCompactOperator (J hk W hw) := by
  have : CompleteSpace (space hk W hw) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  obtain ⟨C,hC,hbnd⟩ := Weight.J_bound v z S hk hc
  refine Compactness.entropy_compact height hv hz (J hk W hw) (smoothCore hk W hw)
    (dense (A hk) (derivL W hk hw)) (rep hk W hw)
    (smooth_rep hk W hw) (test_mass hk W hw) (contractive (A hk) (derivL W hk hw)) hC ?_
  intro u
  refine ⟨fun y => ‖W y (fderiv ℝ (rep hk W hw u) y)‖^2,?_ ,
    fun _ => sq_nonneg _,gradient_bound hk W hw u,?_⟩
  · exact ((smooth_differential W hw (liftTest (A hk) (derivL W hk hw) u)).norm.pow 2)
  intro y hy d
  have g := dual_cauchy _ (Weight.det_pos v F z S hv hd y hy) (he y hy).1
    (fderiv ℝ (rep hk W hw u) y) d
  rw [← hf y hy] at g
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e : dot (Weight.M v F z S y d) d =
      dot (fderiv ℝ (Input.Reference.g v F z) y d) d + dot (S y d) d := by
    simp [Weight.M,dot]
    ring
  rw [e]
  exact add_le_add le_rfl (hbnd y (interior_subset hy) d)

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B]

/-- Apply the existing compact perturbation inverse to the new proof of
kernel exclusion. The mass map need not be assumed injective. -/
theorem inverse_from_approximation
    (hk : IsCompact K) (W : Plane → DualPlane →L[ℝ] B) (hw : Continuous W)
    (m : space hk W hw →L[ℝ] ℝ) (me : m (unitTest hk W hw) ≠ 0)
    (hc : IsCompactOperator (J hk W hw))
    {r : ℝ} {D : tests → L K ℝ} {ρ : Plane → ℝ}
    (hr : 0 < r) (ha : Approximation hk W hw D)
    (hρ : ∀ᵐ q ∂volume.restrict K, 0 < ρ q)
    (hs : SmoothRemainder hk W hw D r ρ) :
    let j := J hk W hw
    let e := unitTest hk W hw
    ∃ (R : L K ℝ × ℝ →L[ℝ] space hk W hw × ℝ) (M : ℝ), 0 < M ∧
      ∀ g b, ‖R (g,b)‖ ≤ M * max ‖g‖ ‖b‖ ∧
        ∀ x, x = R (g,b) ↔ m x.1 = b ∧
          ∀ y, -energy j x.1 y + r * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫ := by
  have : CompleteSpace (space hk W hw) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  refine weak_inverse (J hk W hw) (unitTest hk W hw) m r (constant_energy hk W hw) me ?_ hc
  intro x hx
  refine ⟨0, ?_⟩
  rw [zero_smul]
  exact approximation_excludes hk W hw hr ha hρ hs x hx

#print axioms labelled_weight
#print axioms labelled_compact
#print axioms inverse_from_approximation
end PolarVolumes.Linearization.Model

import Results.MetricFactor
import Results.WeightExtension

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Transverse Sublevel Gap Label
open scoped ContDiff RealInnerProductSpace
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

/- No a priori continuous factorization at the corners is needed. -/
set_option maxHeartbeats 1000000 in
theorem labelled_inverse (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (P : AtTime (body v z) φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (S : Plane → End2)
    (hc : ∀ y ∈ body v z, ContinuousAt S y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z S y)
    (he : ∀ y ∈ interior (body v z), let G := Weight.M v F z S y
      G e₀ 1 = G e₁ 0 ∧ 0 < G e₀ 0 ∧ 0 < G e₁ 1) :
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
      (∀ y ∈ interior (body v z), ∀ α, ‖W y α‖^2 = cotNorm (Weight.M v F z S y) α) ∧
      ∀ (m : space P.compact W hw →L[ℝ] ℝ), m (unitTest P.compact W hw) ≠ 0 →
      SmoothRegularity (J P.compact W hw) (body v z) φ p
        (smoothCore P.compact W hw) (rep P.compact W hw) →
      let j := J P.compact W hw
      let e := unitTest P.compact W hw
      ∃ (T : L (body v z) ℝ × ℝ →L[ℝ] space P.compact W hw × ℝ) (M : ℝ), 0 < M ∧
      ∀ f b, ‖T (f,b)‖ ≤ M * max ‖f‖ ‖b‖ ∧
        ∀ x, x = T (f,b) ↔ m x.1 = b ∧
          ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪f,j y⟫ := by
  
  obtain ⟨a,b,c,ha,hb,hc',inv⟩ := Weight.entries v F z S hv hc hd
  obtain ⟨C,hC,hbnd⟩ := Weight.J_bound v z S P.compact hc
  let W := factor a b c
  have hw : Continuous W := factor_continuous a b c ha hb hc'
  have hw' (y) (hy : y ∈ interior (body v z)) (α : DualPlane) :
      ‖W y α‖^2 = cotNorm (Weight.M v F z S y) α := by
    obtain ⟨h1,h2,h3⟩ := he y hy
    exact square_root a b c y α _ (Weight.det_pos v F z S hv hd y hy) h1 h2 h3 (inv y hy)
  refine ⟨W,hw,hw',?_⟩
  intro m me hl
  refine graph_inverse W hw height hv hz P ht hφ hp h₀ hp₀ hC ?_ m me hl
  intro y hy α d
  have g := dual_cauchy _ (Weight.det_pos v F z S hv hd y hy) (he y hy).1 α d
  rw [← hw' y hy α] at g
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e : dot (Weight.M v F z S y d) d =
      dot (fderiv ℝ (Input.Reference.g v F z) y d) d + dot (S y d) d := by
    simp [Weight.M,dot]
    ring
  rw [e]
  exact add_le_add le_rfl (hbnd y (interior_subset hy) d)

#print axioms labelled_inverse
end PolarVolumes.Linearization.Model

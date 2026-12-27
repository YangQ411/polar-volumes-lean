import Results.EntropyControl
import Results.WeightedTransport
import Results.WeakInverse

noncomputable section
namespace PolarVolumes.Linearization
open Area Transverse Sublevel Gap MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
  {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
  {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Smooth weak regularity is a separate PDE obligation. The representative
must agree against every test and the right-hand side may be nonzero. -/
def SmoothRegularity (J : E →L[ℝ] H) (K : Set Plane) (φ : Plane → ℝ) (p : Plane → Plane)
    (D : Submodule ℝ E) (f : D →ₗ[ℝ] Plane → ℝ) : Prop :=
  ∀ (r : ℝ) (x : E) (g : Plane → ℝ), (∀ q ∈ K, ContDiffAt ℝ ∞ g q) →
    (∀ u : D, -energy J x u + r * ⟪J x,J u⟫ = ∫ q in K, g q * f u q) →
    ∃ T : Plane → ℝ, (∀ q ∈ K, ContDiffAt ℝ ∞ T q) ∧
      (∀ u : D, ⟪J x,J u⟫ = ∫ q in K, T q * f u q) ∧
      ∀ s, ((Gap.hm φ s)⁻¹ * Gap.hm (T ∘ p) s).trace + r*T (p s) = g (p s)

theorem weak_gap {K : Set Plane} (J : E →L[ℝ] H) (D : Submodule ℝ E) (hD : Dense (D : Set E))
    (f : D →ₗ[ℝ] Plane → ℝ)
    (P : AtTime K φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (hl : SmoothRegularity J K φ p D f)
    (x : E) (hx : ∀ y, energy J x y = 3*t * ⟪J x,J y⟫) : x = 0 := by
  obtain ⟨T,hs,hm,he⟩ := hl (3*t) x (fun _ => 0) (fun _ _ => contDiffAt_const)
    (fun u => by simp [hx])
  have hT := compact_gap P ht hφ hp h₀ hp₀ hs he
  have htest (u : D) : ⟪J x,J u⟫ = 0 := by
    rw [hm]
    apply integral_eq_zero_of_ae
    filter_upwards [Oscillation.ae_inside P.convex] with q hq
    rw [← P.image] at hq
    obtain ⟨s,rfl⟩ := hq
    simp [show T (p s) = 0 from congrFun hT s]
  have hc : IsClosed {y : E | ⟪J x,J y⟫ = 0} :=
    isClosed_eq (continuous_const.inner J.continuous) continuous_const
  have hz : ⟪J x,J x⟫ = 0 := closure_minimal
    (show (D : Set E) ⊆ {y : E | ⟪J x,J y⟫ = 0} from fun y hy => htest ⟨y,hy⟩) hc (hD x)
  have h := hx x
  rw [energy,hz] at h
  simpa using h

theorem path_weak_inverse [Nonempty ι] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (J : E →L[ℝ] H) (D : Submodule ℝ E) (hD : Dense (D : Set E))
    (f : D →ₗ[ℝ] Plane → ℝ) (hf : ∀ u, ContDiff ℝ 1 (f u))
    (he : ∀ u, (∫ x in body v z, f u x ^ 2) = ‖J u‖^2)
    (hj : ∀ u, ‖J u‖ ≤ ‖u‖)
    {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ u, ∃ G : Plane → ℝ, Continuous G ∧ (∀ z, 0 ≤ G z) ∧
      (∫ z in body v z, G z) ≤ ‖u‖^2 ∧
      ∀ y ∈ interior (body v z), ∀ d : Plane, (fderiv ℝ (f u) y d)^2 ≤
       G y * (dot (fderiv ℝ (Input.Reference.g v F z) y d) d + L * ‖d‖^2))
    (e : E) (m : E →L[ℝ] ℝ) (ce : ∀ y, energy J e y = 0) (me : m e ≠ 0)
    (P : AtTime (body v z) φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (hl : SmoothRegularity J (body v z) φ p D f) :
    ∃ (T : H × ℝ →L[ℝ] E × ℝ) (C : ℝ), 0 < C ∧
    ∀ (f : H) (b : ℝ), ‖T (f,b)‖ ≤ C * max ‖f‖ ‖b‖ ∧
      ∀ x : E × ℝ, x = T (f,b) ↔ m x.1 = b ∧
        ∀ y : E, -energy J x.1 y + 3*t * ⟪J x.1,J y⟫ - x.2 * ⟪J e,J y⟫ = ⟪f,J y⟫ := by
  have hc := Compactness.entropy_compact height hv hz J D hD f hf he hj hL hw
  refine weak_inverse J e m (3*t) ce me (fun x hx => ⟨0,?_⟩) hc
  rw [zero_smul]
  exact weak_gap J D hD f P ht hφ hp h₀ hp₀ hl x hx

#print axioms path_weak_inverse
end PolarVolumes.Linearization

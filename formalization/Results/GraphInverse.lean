import Results.EnergyTests

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)
variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B]
variable (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)

abbrev space (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W) :=
  graphSpace (A hk) (derivL W hk hw)

abbrev J (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W) :=
  mass (A hk) (derivL W hk hw)

abbrev smoothCore (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W) :=
  core (A hk) (derivL W hk hw)

def rep (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W) :
    smoothCore hk W hw →ₗ[ℝ] Plane → ℝ :=
  tests.subtype.comp (liftTest (A hk) (derivL W hk hw))

def unitTest (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W) :=
  test (A hk) (derivL W hk hw) one

theorem smooth_rep (u : smoothCore hk W hw) : ContDiff ℝ 1 (rep hk W hw u) :=
  (tests_smooth (liftTest (A hk) (derivL W hk hw) u)).of_le (by simp)

theorem test_mass (u : smoothCore hk W hw) :
    (∫ y in K, (rep hk W hw u y)^2) = ‖J hk W hw u‖^2 := by
  let v := liftTest (A hk) (derivL W hk hw) u
  have hi : ‖A hk v‖^2 = ∫ y in K, ‖v.val y‖^2 :=
    realize_norm hk tests.subtype (fun u => (tests_smooth u).continuous) v
  change (∫ y in K, (v.val y)^2) = _
  simpa only [Real.norm_eq_abs,sq_abs] using hi.symm.trans
    (congrArg (fun z => ‖z‖^2) (mass_lift (A hk) (derivL W hk hw) u))

theorem gradient_bound (u : smoothCore hk W hw) :
    (∫ y in K, ‖W y (fderiv ℝ (rep hk W hw u) y)‖^2) ≤ ‖u‖^2 := by
  let v := liftTest (A hk) (derivL W hk hw) u
  exact le_trans (le_of_eq (realize_norm hk (differential W)
    (smooth_differential W hw) v).symm) (norm_lift (A hk) (derivL W hk hw) u)

theorem constant_energy (y : space hk W hw) : energy (J hk W hw) (unitTest hk W hw) y = 0 := by
  rw [unitTest,test_energy,deriv_const,inner_zero_left]

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

set_option maxHeartbeats 750000 in
theorem graph_inverse (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (P : AtTime (body v z) φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ y ∈ interior (body v z), ∀ (α : Plane →L[ℝ] ℝ) (d : Plane),
      (α d)^2 ≤ ‖W y α‖^2 * (dot (fderiv ℝ (Input.Reference.g v F z) y d) d + C * ‖d‖^2))
    (m : space P.compact W hw →L[ℝ] ℝ) (me : m (unitTest P.compact W hw) ≠ 0)
    (hl : SmoothRegularity (J P.compact W hw) (body v z) φ p
      (smoothCore P.compact W hw) (rep P.compact W hw)) :
    let j := J P.compact W hw
    let e := unitTest P.compact W hw
    ∃ (T : L (body v z) ℝ × ℝ →L[ℝ] space P.compact W hw × ℝ) (M : ℝ), 0 < M ∧
    ∀ f b, ‖T (f,b)‖ ≤ M * max ‖f‖ ‖b‖ ∧
      ∀ x, x = T (f,b) ↔ m x.1 = b ∧
        ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪f,j y⟫ := by
  have : CompleteSpace (space P.compact W hw) :=
    Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
  refine path_weak_inverse height hv hz (J P.compact W hw) (smoothCore P.compact W hw)
    (dense (A P.compact) (derivL W P.compact hw)) (rep P.compact W hw)
    (smooth_rep P.compact W hw) (test_mass P.compact W hw) (contractive (A P.compact) (derivL W P.compact hw)) hC ?_
    (unitTest P.compact W hw) m (constant_energy P.compact W hw) me P ht hφ hp h₀ hp₀ hl
  intro u
  refine ⟨fun y => ‖W y (fderiv ℝ (rep P.compact W hw u) y)‖^2,?_,
    fun _ => sq_nonneg _,gradient_bound P.compact W hw u,fun y hy d => hdual y hy _ d⟩
  exact ((smooth_differential W hw (liftTest (A P.compact) (derivL W P.compact hw) u)).norm.pow 2)

#print axioms graph_inverse
end PolarVolumes.Linearization.Model

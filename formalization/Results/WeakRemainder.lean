import Results.WeakBochner
import Results.WeakExclusionLimit
import Results.OperatorGraph

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

lemma pullback_square (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) {D : tests → L K ℝ}
    (hD : PullbackOperator K φ p D) (u : tests) :
    let g := lhs (mix φ φ₀ t 0) (Gap.lift u.val p)
    Integrable g ∧ ‖D u‖^2 = ∫ s, g s := by
  have ht : ∀ q ∈ K, ContDiffAt ℝ ∞ u.val q := fun _ _ => (tests_smooth u).contDiffAt
  have hu := (smooth_lift P hφ ht).1
  have he : (fun s => Gap.density (mix φ φ₀ t 0) s * ‖D u (p s)‖^2) =ᵐ[volume]
      lhs (mix φ φ₀ t 0) (Gap.lift u.val p) := by
    filter_upwards [hD u] with s hs
    rw [lhs,← field_eq P hφ hp ht,weighted_eq_lap hφ hp hu (mix_smooth hφ h₀ t 0)
      (path_det P hφ),lap_eq_trace hφ hu,hs,Real.norm_eq_abs,sq_abs]
  have h := change_mass P hφ hp (fun y => ‖D u y‖^2)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp (D u)).aestronglyMeasurable).mp
    (Lp.memLp (D u))
  refine ⟨(integrable_congr he).mp (h.1.mp hi),?_⟩
  apply Eq.trans _ (h.2.trans (integral_congr_ae he))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

set_option maxHeartbeats 1200000 in
theorem path_remainder (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)
    (hW : ∀ x (α : Plane →L[ℝ] ℝ), ‖W (p x) α‖^2 = Q φ x (fun i => α (Gap.e i)))
    {D : tests → L K ℝ} (hD : PullbackOperator K φ p D) :
    SmoothRemainder P.compact W hw D (3*t) (penalty φ φ₀ p t) := by
  intro u
  let v := differential W u
  let b := fun y => ‖v y‖^2
  let ρ := penalty φ φ₀ p t
  let j := Gap.density (mix φ φ₀ t 0)
  let V := Gap.lift u.val p
  let A := fun s => j s * (ρ (p s) * b (p s))
  let E := fun s => j s * b (p s)
  let R := rhs (mix φ φ₀ t 0) V
  obtain ⟨il,nl⟩ := pullback_square P hφ hp h₀ hD u
  obtain ⟨ir,er⟩ := lifted_balance P hφ hp h₀ hp₀ (tests_smooth u) il
  have hu : ∀ q ∈ K, ContDiffAt ℝ ∞ u.val q := fun _ _ => (tests_smooth u).contDiffAt
  obtain ⟨hk,hv⟩ := smooth_lift P hφ hu
  have hvv (s) : b (p s) = Q φ s (val V s) := hW s (fderiv ℝ u.val (p s))
  have hle (s) : A s + 3*t*E s ≤ R s := by
    have hn := trace_nonneg hφ hp hk hv (transported P hφ hu) s
    dsimp only [A,E,R,rhs]
    rw [mul_left_comm (3*t),← mul_add,hvv]
    exact mul_le_mul_of_nonneg_left ((remainder_bound P hφ hp h₀ hp₀ s (val V s)).trans
      (le_add_of_nonneg_left hn)) (density_pos _ _).le
  have ha (s) : 0 ≤ A s := mul_nonneg (density_pos _ _).le
    (mul_nonneg (penalty_pos P hφ hp h₀ hp₀ _).le (sq_nonneg _))
  have cb : Continuous b := (smooth_differential W hw u).norm.pow 2
  have cr : Continuous (ρ ∘ p) := by
    have e : ρ ∘ p = fun s => 3*(1-t) / lap φ₀ φ s := by
      funext s
      rw [Function.comp_apply,show ρ = penalty φ φ₀ p t from rfl,penalty,
        Function.leftInverse_invFun P.injective s]
    rw [e]
    exact continuous_const.div (Trace.lap_smooth h₀ hp₀ hφ).continuous
      (fun s => (Trace.lap_pos h₀ hp₀ hφ hp s).ne')
  have ca : Continuous A := (density_smooth (mix_smooth hφ h₀ t 0)).continuous.mul
    (cr.mul (cb.comp P.smooth.continuous))
  have ia : Integrable A := by
    apply ir.mono' ca.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_of_nonneg (ha s)]
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) P.time.1)
      (mul_nonneg (density_pos _ _).le (sq_nonneg _)))).trans (hle s)
  have mb := change_mass P hφ hp b
  have ib : Integrable E := mb.1.mp (cb.continuousOn.integrableOn_compact P.compact)
  have ma := change_mass P hφ hp (fun y => ρ y * b y)
  have he : (fun y => ρ y * ‖derivL W P.compact hw u y‖^2) =ᵐ[volume.restrict K]
      (fun y => ρ y * b y) := by
    filter_upwards [realize_ae P.compact (differential W) (smooth_differential W hw) u] with y hy
    exact congrArg (fun w : B => ρ y * ‖w‖^2) hy
  refine ⟨(integrable_congr he).mpr (ma.1.mpr ia),?_⟩
  have ne : ‖derivL W P.compact hw u‖^2 = ∫ s, E s :=
    (realize_norm P.compact (differential W) (smooth_differential W hw) u).trans mb.2
  rw [integral_congr_ae he,ma.2,ne,nl,← er,le_sub_iff_add_le]
  have h := integral_mono (ia.add (ib.const_mul (3*t))) ir hle
  simp only [Pi.add_apply] at h
  rw [integral_add ia (ib.const_mul (3*t)),integral_const_mul] at h
  exact h

#print axioms path_remainder
#print axioms penalty_pos
end PolarVolumes.Linearization.Model

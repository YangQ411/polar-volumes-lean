import Results.ESpatialMean
import Results.ESpatialAction
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
variable {K V W X : Type} [TopologicalSpace K] [DiscreteTopology K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : K → K → ℝ}

variable [ProperSpace V] {g : V → W}

lemma uniform_bounds (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 ≤ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Field w V, ‖u‖ ≤ r →
      (∀ x, ‖g (u.val.1 x)‖ ≤ M) ∧
      (∀ x y, ‖w x y • (g (u.val.1 x) - g (u.val.1 y))‖ ≤ M) := by
  obtain ⟨a,ha⟩ := (isCompact_closedBall (0:V) r).exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0:V) r).exists_bound_of_continuousOn
    (hg.fderiv_right (m:=∞) (by simp)).continuous.continuousOn
  have hb' := (norm_nonneg _).trans (hb 0 (mem_closedBall_self hr))
  refine ⟨max a (b*r),le_max_of_le_right (by positivity),?_⟩
  intro u hu
  have h (x : K) : u.val.1 x ∈ closedBall (0:V) r := by
    rw [mem_closedBall,dist_zero_right]
    exact (point_bound u x).trans hu
  refine ⟨fun x => (ha _ (h x)).trans (le_max_left _ _),?_⟩
  intro x y
  have k := (convex_closedBall (0:V) r).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hg.differentiable (by simp) t) hb (h y) (h x)
  have h' := (diff_bound u x y).trans hu
  rw [norm_smul] at h' ⊢
  refine le_max_of_le_right ((mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' hb'

def substField (w : K → K → ℝ) (hg : ContDiff ℝ ∞ g) (u : Field w V) : Field w W :=
  let b := uniform_bounds (w:=w) hg (norm_nonneg u)
  pack w (fun x => g (u.val.1 x)) b.choose (b.choose_spec.2 u le_rfl).1 (b.choose_spec.2 u le_rfl).2

theorem substField_val (hg : ContDiff ℝ ∞ g) (u : Field w V) (x : K) :
    (substField w hg u).val.1 x = g (u.val.1 x) := rfl

lemma subst_bounded (hg : ContDiff ℝ ∞ g) (r : ℝ) (hr : 0 ≤ r) :
    ∃ M, ∀ u : Field w V, ‖u‖ ≤ r → ‖substField w hg u‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := uniform_bounds (w:=w) hg hr
  exact ⟨M,fun u hu => field_le _ hM (h u hu).1 (h u hu).2⟩

def substD (w : K → K → ℝ) (hg : ContDiff ℝ ∞ g) (u : Field w V) :
    Field w V →L[ℝ] Field w W :=
  contract w (substField w (hg.fderiv_right (m:=∞) (by simp)) u)

theorem substD_at (hg : ContDiff ℝ ∞ g) (u v : Field w V) (x : K) :
    (substD w hg u v).val.1 x = fderiv ℝ g (u.val.1 x) (v.val.1 x) := contract_at _ _ _

theorem substD_eval (hg : ContDiff ℝ ∞ g) (u : Field w V) (x : K) :
    HasFDerivAt (fun t => (substField w hg t).val.1 x) ((atPoint w W x).comp (substD w hg u)) u := by
  refine (((hg.differentiable (by simp) (u.val.1 x)).hasFDerivAt.comp u
    (atPoint w V x).hasFDerivAt)).congr_fderiv ?_
  exact ContinuousLinearMap.ext (fun v => (substD_at hg u v x).symm)

theorem subst_cont (w : K → K → ℝ) (hg : ContDiff ℝ ∞ g) :
    Continuous (substField w hg) := by
  apply field_continuous (substD_eval hg)
  intro r hr
  obtain ⟨M,hM⟩ := subst_bounded (w:=w) (hg.fderiv_right (m:=∞) (by simp)) r hr
  refine ⟨2*M,?_⟩
  intro u hu
  have hm := hM u hu
  have hn := (norm_nonneg (substField w (hg.fderiv_right (m:=∞) (by simp)) u)).trans hm
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  exact (contracted (substField w (hg.fderiv_right (m:=∞) (by simp)) u) a).choose_spec.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two) (norm_nonneg a))

theorem subst_deriv (hg : ContDiff ℝ ∞ g) (u : Field w V) :
    HasFDerivAt (substField w hg) (substD w hg u) u :=
  field_hasFDeriv (substD_eval hg)
    ((contract (V:=V) (W:=W) w).continuous.comp
    (subst_cont w (hg.fderiv_right (m:=∞) (by simp)))) u

theorem subst_smooth (w : K → K → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (substField w hg) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing W with
  | zero => simpa using subst_cont w hg
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (subst_deriv hg u).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (substField w hg) = substD w hg from funext fun u => (subst_deriv hg u).fderiv]
    exact (ContinuousLinearMap.contDiff (F:=Field w V →L[ℝ] Field w W) (contract (V:=V) (W:=W) w)).comp (ih (hg.fderiv_right (m:=∞) (by simp)))

#print axioms subst_smooth
end PolarVolumes.Spatial

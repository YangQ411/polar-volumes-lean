import Results.OpenLog
import Mathlib.Analysis.Calculus.ContDiff.Operations
noncomputable section
namespace PolarVolumes.OpenPath
open Filter Set Lifted
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 14000
set_option synthInstance.maxHeartbeats 320000

variable {Y K X : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : Bilin Y) (e : K → Y →L[ℝ] ℝ) (F : Y → Y)
    (h0 : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ Y) 0)
    (he : ∀ a b, (∀ x, e x a = e x b) → a = b)
    (hm : ∀ a b x, e x (m a b) = e x a * e x b)
    (hf : ∀ v, ‖v‖ < 1/2 → ∀ x, 0 < 1 + e x v ∧ e x (F v) = Real.log (1 + e x v))

include h0 he hm hf in
theorem rebase_deriv {u : Y} (hu : ‖u‖ < 1/2)
    (hi : (ContinuousLinearMap.id ℝ Y + m u).IsInvertible) :
    HasFDerivAt F (ContinuousLinearMap.id ℝ Y + m u).inverse u := by
  let A := (ContinuousLinearMap.id ℝ Y + m u).inverse
  have haux : HasFDerivAt (fun z => A (z - u)) A u := by
    exact A.hasFDerivAt.comp u ((hasFDerivAt_id (𝕜:=ℝ) u).sub_const u)
  have hlog : HasFDerivAt F (ContinuousLinearMap.id ℝ Y) (A (u-u)) := by
    simpa using h0.hasFDerivAt
  have h := ((hlog.comp u haux).const_add (F u))
  have h' : HasFDerivAt (fun z => F u + F (A (z-u))) A u := by
    simpa using! h
  apply h'.congr_of_eventuallyEq
  have hv : ∀ᶠ z in 𝓝 u, ‖A (z-u)‖ < 1/2 :=
    haux.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by simp))
  filter_upwards [hv, continuousAt_id.norm.tendsto.eventually (gt_mem_nhds hu)] with z hz hz'
  apply he
  intro x
  have hA := hi.inverse_apply_eq.mp (show (ContinuousLinearMap.id ℝ Y + m u).inverse (z-u) = A (z-u) from rfl)
  have ht := congrArg (e x) hA
  rw [map_sub, add_apply, ContinuousLinearMap.id_apply, map_add, hm] at ht
  have hh : 1 + e x z = (1 + e x u) * (1 + e x (A (z-u))) := by linarith
  rw [map_add, (hf z hz' x).2, (hf u hu x).2, (hf _ hz x).2, hh,
    Real.log_mul (hf u hu x).1.ne' (hf _ hz x).1.ne']

include h0 he hm hf in
theorem rebase_smooth :
    ∀ᶠ u in 𝓝 (0:Y), ContDiffAt ℝ ∞ F u := by
  let M := fun v : Y => ContinuousLinearMap.id ℝ Y + m v
  let S := {v : Y | ‖v‖ < 1/2 ∧ (M v).IsInvertible}
  have hM : ContDiff ℝ ∞ M := contDiff_const.add m.contDiff
  have hs : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hM.continuous)
  have hh : ContDiffOn ℝ ∞ F S := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen hs]
    refine ⟨fun v hv => (rebase_deriv m e F h0 he hm hf hv.1 hv.2).differentiableAt.differentiableWithinAt, ?_⟩
    have hI : ContDiffOn ℝ ∞ (fun v => (M v).inverse) S := by
      intro v hv
      exact (hv.2.contDiffAt_map_inverse.comp v hM.contDiffAt).contDiffWithinAt
    exact hI.congr fun v hv => (rebase_deriv m e F h0 he hm hf hv.1 hv.2).fderiv
  have hz : (0:Y) ∈ S := by
    refine ⟨by simp, ?_⟩
    change (ContinuousLinearMap.id ℝ Y + m 0).IsInvertible
    rw [map_zero,add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  filter_upwards [hs.mem_nhds hz] with u hu
  exact hh.contDiffAt (hs.mem_nhds hu)

theorem log_poly (T : X →L[ℝ] Y) (B : QuadraticMap X Y)
    (hs : ∀ᶠ u in 𝓝 (0:Y), ContDiffAt ℝ ∞ F u) :
    ∀ᶠ k in 𝓝 (0:X), ContDiffAt ℝ ∞ (fun k => F (T k + B k k)) k ∧ ‖T k + B k k‖ < 1/2 := by
  have h : ContDiff ℝ ∞ (fun k => T k + B k k) :=
    T.contDiff.add (B.contDiff.clm_apply contDiff_id)
  have ht : Tendsto (fun k => T k + B k k) (𝓝 0) (𝓝 0) := by
    simpa using h.continuous.tendsto 0
  filter_upwards [ht.eventually hs,ht.eventually (Metric.ball_mem_nhds (0:Y)
    (by norm_num : (0:ℝ) < 1/2))] with k hk hsmall
  rw [dist_zero_right] at hsmall
  exact ⟨hk.comp k h.contDiffAt, hsmall⟩

variable {Q : Type} [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ} {p : K → Q}

theorem logOne_near :
    ∀ᶠ u in 𝓝 (0:X0 w p), ContDiffAt ℝ ∞ logOne u := by
  let E : K → X0 w p →L[ℝ] ℝ := fun x => (atPoint w ℝ x).comp (compatible w p).subtypeL
  exact rebase_smooth (Y:=X0 w p) (product w p) E logOne logOne_strict
    (fun _ _ h => xext h) (fun _ _ _ => rfl) (fun _ h => logOne_val h.le)

theorem smooth_log (T : X →L[ℝ] X0 w p) (B : QuadraticMap X (X0 w p)) :
    ∀ᶠ k in 𝓝 (0:X), ContDiffAt ℝ ∞ (fun k => logOne (T k + B k k)) k ∧
      ∀ x, 0 < 1 + val (T k + B k k) x ∧
        val (logOne (T k + B k k)) x = Real.log (1 + val (T k + B k k) x) := by
  filter_upwards [log_poly (Y:=X0 w p) logOne T B logOne_near] with k hk
  exact ⟨hk.1,logOne_val hk.2.le⟩

#print axioms rebase_deriv
#print axioms logOne_near
#print axioms smooth_log
end PolarVolumes.OpenPath

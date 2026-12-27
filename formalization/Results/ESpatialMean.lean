import Results.LiftedLog
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
variable {K V W X : Type} [TopologicalSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : K → K → ℝ}

theorem field_mean {F : X → Field w W} {D : X → X →L[ℝ] Field w W}
    (hd : ∀ z x, HasFDerivAt (fun t => (F t).val.1 x) ((atPoint w W x).comp (D z)) z)
    (A : X →L[ℝ] Field w W) {r B : ℝ} (hb : 0 ≤ B)
    {u v z : X} (hu : u ∈ closedBall z r) (hv : v ∈ closedBall z r)
    (h : ∀ a ∈ closedBall z r, ‖D a - A‖ ≤ B) :
    ‖F u - F v - A (u-v)‖ ≤ B * ‖u-v‖ := by
  have est (L : Field w W →L[ℝ] W) (hl : ∀ y, ‖L y‖ ≤ ‖y‖)
      (hh : ∀ a, HasFDerivAt (fun t => L (F t)) (L.comp (D a)) a) :
      ‖L (F u - F v - A (u-v))‖ ≤ B * ‖u-v‖ := by
    rw [map_sub,map_sub]
    refine (convex_closedBall z r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ:=L.comp A) (fun a _ => (hh a).hasFDerivWithinAt) ?_ hv hu
    intro a ha
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro t
    simp only [sub_apply,ContinuousLinearMap.comp_apply,← map_sub]
    exact (hl _).trans ((D a - A).le_of_opNorm_le (h a ha) _)
  refine field_le _ (by positivity) (fun x => est (atPoint w W x) (fun y => point_bound y x) (fun a => hd a x)) ?_
  intro x y
  let L := w x y • (atPoint w W x - atPoint w W y)
  refine est L (fun a => diff_bound a x y) ?_
  intro a
  exact ((hd a x).sub (hd a y)).const_smul (w x y)

lemma field_hasFDeriv {F : X → Field w W} {D : X → X →L[ℝ] Field w W}
    (hd : ∀ z x, HasFDerivAt (fun t => (F t).val.1 x) ((atPoint w W x).comp (D z)) z)
    (hc : Continuous D) (v : X) :
    HasFDerivAt F (D v) v := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc'
  obtain ⟨r,hr,h⟩ := (Metric.continuousAt_iff (f:=D) (a:=v)).mp (hc.continuousAt (x:=v)) c hc'
  filter_upwards [closedBall_mem_nhds v (half_pos hr)] with u hu
  refine field_mean hd (D v) hc'.le hu (mem_closedBall_self (half_pos hr).le) ?_
  intro a ha
  erw [← dist_eq_norm (D a) (D v)]
  exact (h ((mem_closedBall.mp ha).trans_lt (half_lt_self hr))).le

lemma field_continuous {F : X → Field w W} {D : X → X →L[ℝ] Field w W}
    (hd : ∀ z x, HasFDerivAt (fun t => (F t).val.1 x) ((atPoint w W x).comp (D z)) z)
    (hc : ∀ r : ℝ, 0 ≤ r → ∃ M : ℝ, ∀ z, ‖z‖ ≤ r → ‖D z‖ ≤ M) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro v
  obtain ⟨M,hM⟩ := hc (‖v‖ + 1) (by positivity)
  have hm := (norm_nonneg (D v)).trans (hM v (le_add_of_nonneg_right zero_le_one))
  apply continuousAt_of_locally_lipschitz zero_lt_one M
  intro u hu
  have j : ∀ a ∈ closedBall v 1, ‖D a - 0‖ ≤ M := by
    intro a ha
    erw [sub_zero (D a)]
    exact hM _ (by have t := dist_triangle a v 0; simp only [dist_zero_right] at t; linarith [mem_closedBall.mp ha])
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [zero_apply, sub_zero] using
    field_mean hd 0 hm (mem_closedBall.mpr hu.le) (mem_closedBall_self zero_le_one) j

#print axioms field_mean
#print axioms field_continuous
#print axioms field_hasFDeriv
end PolarVolumes.Spatial

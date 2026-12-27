import Results.ESpatialInterpolate
import Results.PerturbSolve
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

theorem linear_of_sub {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V) (C : ℝ)
    (h : ∀ x y, f (x-y) = f x - f y) (b : ∀ x, ‖f x‖ ≤ C * ‖x‖) :
    ∃ A : X →L[ℝ] V, ∀ x, A x = f x := by
  let F : X →+ V := {
    toFun := f
    map_zero' := by simpa using h 0 0
    map_add' := fun x y => sub_eq_iff_eq_add.mp (by simpa using (h (x+y) y).symm) }
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_of_locally_lipschitz zero_lt_one C
    intro y _
    change dist (f y) (f x) ≤ _
    rw [dist_eq_norm,dist_eq_norm,← h]
    exact b _
  exact ⟨F.toRealLinearMap hc,fun _ => rfl⟩

theorem response_exists {β : ℝ} (hb : 0 < β) (hl : β < 1) :
    ∃ N : Source β →L[ℝ] SectionSpace β FullJet, ∀ q x, (N q).val.1 x = entries (solve q) x.x := by
  obtain ⟨C,hC,H⟩ := localized_jet hb hl
  have e (q : Source β) :
      ∃ v : SectionSpace β FullJet, ‖v‖ ≤ 2*C*‖q‖ ∧ ∀ x, v.val.1 x = entries (solve q) x.x := by
    have ⟨hb',hd⟩ := entries_bound hb hl (mul_nonneg (norm_nonneg q) hC.le)
      (H (norm_nonneg _) (data_cont hb q) (data_bound q))
    refine held_field (f:=entries (solve q)) (by positivity) ⟨fun x => (hb' x).trans ?_,?_⟩
    · nlinarith [mul_nonneg (norm_nonneg q) hC.le]
    intro x y
    exact (hd x y).trans_eq (by ring)
  choose S hs he using e
  have hsub (u v : Source β) : S (u-v) = S u - S v := by
    apply field_ext
    intro x
    change _ = (S u).val.1 x - (S v).val.1 x
    rw [he,he,he]
    exact entries_sub hb hl u v x.x
  obtain ⟨L,hL⟩ := linear_of_sub S (2*C) hsub hs
  exact ⟨L, fun q x => by rw [hL,he]⟩

#print axioms response_exists
end PolarVolumes.Spatial

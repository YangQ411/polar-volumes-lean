import Results.OpenRatio
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {K Q X : Type} [TopologicalSpace K] [DiscreteTopology K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ} {p : K → Q}

theorem log_strict_aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (B : QuadraticMap X Y) (logOne : Y → Y) (hs : HasStrictFDerivAt logOne (ContinuousLinearMap.id ℝ Y) 0) :
    HasStrictFDerivAt (fun k => logOne (T k + B k k)) T 0 := by
  have q : HasStrictFDerivAt (𝕜:=ℝ) (fun x => B x x) 0 0 := by
    apply (B.hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id (𝕜:=ℝ) (0:X))).congr_fderiv
    simp
  have g : HasStrictFDerivAt (𝕜:=ℝ) (fun x => T x + B x x) T 0 := by
    simpa using! T.hasStrictFDerivAt.add q
  have hh : HasStrictFDerivAt (𝕜:=ℝ) logOne (ContinuousLinearMap.id ℝ Y)
      (T 0 + B 0 0) := by simpa using hs
  exact hh.comp (0:X) g

theorem near_zero {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    (B : QuadraticMap X Y) (A : X →L[ℝ] Y) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in 𝓝 (0:X), ‖T k + B k k‖ < 1/2 ∧ ‖A k‖ < δ := by
  have hT : Continuous (fun k => ‖T k + B k k‖) := (T.continuous.add (B.continuous.clm_apply continuous_id)).norm
  have hH : Continuous (fun k => ‖A k‖) := A.continuous.norm
  exact ((hT.tendsto 0).eventually (gt_mem_nhds (by simp : ‖T 0 + B 0 0‖ < 1/2))).and
    ((hH.tendsto 0).eventually (gt_mem_nhds (by simpa using hd : ‖A 0‖ < δ)))

def strict_log (T : X →L[ℝ] X0 w p) (B : QuadraticMap X (X0 w p)) :=
  log_strict_aux (X:=X) (Y:=X0 w p) T B (logOne (p:=p) (w:=w)) (logOne_strict (p:=p) (w:=w))

#check strict_log

theorem hermitian_log (G : Block (X0 w p)) (H : Block (X →L[ℝ] X0 w p))
    {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ x, δ ≤ (atSite G x).a)
    (hg : ∀ x, δ ≤ determinant (atSite G x)) :
    ∃ (T : X →L[ℝ] X0 w p) (B : QuadraticMap X (X0 w p)),
      HasStrictFDerivAt (fun k => logOne (T k + B k k)) T 0 ∧
      (∀ k x, val (T k) x = mixed (atSite G x) (atInc H k x) / determinant (atSite G x)) ∧
      ∀ᶠ k in 𝓝 (0:X), ∀ x, let A := atSite G x; let D := plus A (atInc H k x); Positive D ∧ 0 < determinant D ∧
        val (logOne (T k + B k k)) x = Real.log (determinant D / determinant A) := by
  obtain ⟨T,B,h⟩ := normalized_terms G H hd hg
  refine ⟨T,B,?_,fun k x => (h k x).1,?_⟩
  · exact strict_log T B
  filter_upwards [near_zero (Y:=X0 w p) T B H.a hd] with k hsmall
  obtain ⟨hk,hl⟩ := hsmall
  intro x
  have hp : 0 < (plus (atSite G x) (atInc H k x)).a := by
    have hu := (abs_lt.mp ((val_le (H.a k) x).trans_lt hl)).1
    change 0 < (atSite G x).a + val (H.a k) x
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp ((neg_le_neg (ha x)).trans_lt hu)
  have eq := (h k x).2.2
  obtain ⟨hv,he⟩ := logOne_val (u:=T k + B k k) (le_of_lt hk) x
  rw [eq] at hv he
  have hd' := (div_pos_iff_of_pos_right (hd.trans_le (hg x))).mp hv
  exact ⟨positive _ hp hd',hd',he⟩

#print axioms hermitian_log
end PolarVolumes.OpenPath

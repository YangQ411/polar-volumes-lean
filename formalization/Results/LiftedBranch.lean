import Results.LiftedImplicit
import Results.LiftedLog
noncomputable section
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000

namespace PolarVolumes.Lifted
open Filter ContinuousLinearMap
open scoped Topology

variable {K Q X Y : Type} [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ}
    {p : K → Q} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem log_zero : logOne (0:X0 w p) = 0 := by
  apply xext
  intro x
  rw [(logOne_val (u:=(0:X0 w p)) (by simp) x).2]
  change Real.log (1 + 0) = 0
  simp

abbrev QuadraticMap (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := V →L[ℝ] V →L[ℝ] W

theorem ratio_small {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : X →L[ℝ] V) (B : QuadraticMap X V) {k : ℝ → X}
    (hk : k 0 = 0) (hc : ContinuousAt k 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ‖T (k t) + B (k t) (k t)‖ < 1/2 := by
  have hh : ContinuousAt (fun t => T (k t) + B (k t) (k t)) 0 :=
    (T.continuous.continuousAt.comp hc).add ((B.continuous.continuousAt.comp hc).clm_apply hc)
  have ht := hh.norm.tendsto
  simp only [hk, map_zero,ContinuousLinearMap.zero_apply, add_zero,norm_zero] at ht
  exact ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))

/-- The determinant polynomial is normalized by its positive base determinant.
The trace T is part of the supplied augmented operator. This lemma isolates
the functional analytic step from the geometric and PDE obligations. -/
theorem implicit_log (A : X ≃L[ℝ] Y) (b : Y) (T : X →L[ℝ] X0 w p)
    (B : QuadraticMap X (X0 w p))
    (out : X0 w p →L[ℝ] Y) (M : X →L[ℝ] Y) :
    let R := defect logOne T B out M
    HasStrictFDerivAt (𝕜:=ℝ) R 0 0 ∧
    ∃ k : ℝ → X, k 0 = 0 ∧ ContinuousAt k 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), A (k t) + R (t,k t) + t • b = 0 ∧
        ∀ x : K, let u := T (k t) + B (k t) (k t); 0 < 1 + val u x ∧ val (logOne u) x = Real.log (1 + val u x)) ∧
      ∀ᶠ z : ℝ × X in 𝓝 0, A z.2 + R z + z.1 • b = 0 → z.2 = k z.1 := by
  let R := defect logOne T B out M
  have h : HasStrictFDerivAt (𝕜:=ℝ) R 0 0 := defect_strict _ _ _ _ _ logOne_strict
  have h0 : R 0 = 0 := by simp [R,defect,log_zero]
  obtain ⟨k,hk,hc,he,hu⟩ := local_branch A b R h0 h
  refine ⟨h,k,hk,hc,?_,hu⟩
  filter_upwards [he, ratio_small (V:=X0 w p) T B hk hc] with t ht' hs
  exact ⟨ht',fun x => logOne_val (le_of_lt hs) x⟩

#print axioms implicit_log
end PolarVolumes.Lifted

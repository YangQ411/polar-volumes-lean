import Results.GraphInverse
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter MeasureTheory WithLp Linearization Linearization.Model
open scoped Topology RealInnerProductSpace
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B]

theorem l2_represent (hk : IsCompact K) {f : Plane → B} (hf : ContinuousOn f K) :
    ∃ v : Model.L K B, ⇑v =ᵐ[volume.restrict K] f := by
  have hm : MemLp f 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm
      (hf.aestronglyMeasurable_of_isCompact hk hk.measurableSet)).mpr
      ((hf.norm.pow 2).integrableOn_compact hk)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem l2_of_uniform (hk : IsCompact K) {u : ℕ → Model.L K B} {v : Model.L K B}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, ∀ᵐ x ∂volume.restrict K, ‖u n x - v x‖ ≤ e n) :
    Tendsto u atTop (𝓝 v) := by
  have hm : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hk.measure_lt_top⟩
  have ht : Tendsto (fun n => volume.real K * e n ^ 2) atTop (𝓝 0) :=
    by simpa using (he.pow 2).const_mul (volume.real K)
  have hd : Tendsto (fun n => dist (u n) v ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) ?_ ht
    intro n
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    have hbound : (∫ _ in K, e n ^ 2) = volume.real K * e n ^ 2 := by
      rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Measure.real]
    rw [← hbound]
    apply integral_mono_of_nonneg
    · filter_upwards with x
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · exact integrable_const _
    · filter_upwards [h n,Lp.coeFn_sub (u n) v] with x hx hx'
      rw [real_inner_self_eq_norm_sq,hx']
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [tendsto_iff_dist_tendsto_zero]
  simpa using hd.sqrt

#print axioms l2_of_uniform
end PolarVolumes.LocalLift
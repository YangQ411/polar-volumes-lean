import Results.SobolevSource

noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

lemma coefficient_limit (ho : IsOpen V) (hk : IsCompact (closure V))
    (a : ℝ → Z → ℝ) (ha : ContinuousOn (Function.uncurry a) ((Icc (0:ℝ) 1) ×ˢ closure V))
    (u : Scalar V) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (0:ℝ) 1) (ht' : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in V, a (t n) z * u z) atTop (𝓝 (∫ z in V, a 0 z * u z)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn ha
  have : IsFiniteMeasure (volume.restrict V) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have hu := (Lp.memLp u).integrable (by norm_num)
  refine tendsto_integral_of_dominated_convergence (fun z => M * ‖u z‖)
    ?_ (hu.norm.const_mul M) ?_ ?_
  · intro n
    have hn : ContinuousOn (a (t n)) V :=
      ha.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨ht n,subset_closure hz⟩)
    exact (hn.aestronglyMeasurable ho.measurableSet).mul hu.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (t n,z) ⟨ht n,subset_closure hz⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have hl : Tendsto (fun n => (t n,z)) atTop
        (𝓝[(Icc (0:ℝ) 1) ×ˢ closure V] (0,z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht'.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n => ⟨ht n,subset_closure hz⟩⟩
    exact ((ha (0,z) ⟨⟨le_rfl,zero_le_one⟩,subset_closure hz⟩).tendsto.comp hl).mul
      tendsto_const_nhds

theorem supported_limit (ho : IsOpen V) (hk : IsCompact (closure V))
    {C : Z → Matrix Idx Idx ℝ} (hc : SmoothCoeff (closure V) C)
    {g : Idx → Scalar V} {G : Scalar V} {ψ : ℝ → Z → ℝ}
    (hm : ContinuousOn (Function.uncurry ψ) ((Icc (0:ℝ) 1) ×ˢ closure V))
    (hd : ∀ i, ContinuousOn (fun w : ℝ × Z => realGrad (ψ w.1) w.2 i)
      ((Icc (0:ℝ) 1) ×ˢ closure V))
    (hw : ∀ t, 0 < t → (∫ z in V, ψ t z * G z) =
      -∑ i, ∑ j, ∫ z in V, (realGrad (ψ t) z i * C z i j) * g j z) :
    (∫ z in V, ψ 0 z * G z) =
      -∑ i, ∑ j, ∫ z in V, (realGrad (ψ 0) z i * C z i j) * g j z := by
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n) : 0 < t n := by unfold t; positivity
  have ht (n) : t n ∈ Icc (0:ℝ) 1 :=
    ⟨(hp n).le,(div_le_one (by positivity)).mpr (by simp)⟩
  have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi (i j : Idx) : ContinuousOn (fun z => C z i j) (closure V) :=
    fun z hz => (hc z hz i j).continuousAt.continuousWithinAt
  have hh : Tendsto (fun n => ∑ i, ∑ j, ∫ z in V, (realGrad (ψ (t n)) z i * C z i j) * g j z)
      atTop (𝓝 (∑ i, ∑ j, ∫ z in V, (realGrad (ψ 0) z i * C z i j) * g j z)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact coefficient_limit ho hk (fun r z => realGrad (ψ r) z i * C z i j)
      ((hd i).mul ((hi i j).comp continuousOn_snd (fun _ h => h.2))) (g j) ht ht'
  apply tendsto_nhds_unique (coefficient_limit ho hk ψ hm G ht ht')
  exact hh.neg.congr' (Eventually.of_forall fun n => (hw _ (hp n)).symm)

#print axioms coefficient_limit
#print axioms supported_limit
end PolarVolumes.LocalLift.Sobolev

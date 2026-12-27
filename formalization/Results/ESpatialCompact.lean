import Results.DistributionPoisson
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000

open MeasureTheory Schauder Schauder.Newton
variable {f g : E → ℝ}

lemma dir_c1 (hg : ContDiff ℝ 2 g) (v : E) :
    ContDiff ℝ 1 (dirD v g) :=
  (hg.fderiv_right (by norm_num)).clm_apply contDiff_const

lemma dir_c0 (hg : ContDiff ℝ 1 g) (v : E) :
    Continuous (dirD v g) :=
  hg.continuous_fderiv (by simp) |>.clm_apply continuous_const

lemma dir2 (hg : ContDiff ℝ 2 g) (v x : E) :
    dirD v (dirD v g) x = fderiv ℝ (fderiv ℝ g) x v v := by
  have hh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  unfold dirD
  rw [fderiv_clm_apply (hh.differentiable (by simp) x) (differentiableAt_const v)]
  simp

lemma lap_c0 (hg : ContDiff ℝ 2 g) : Continuous (lap g) :=
  continuous_finsetSum _ (fun _ _ => dir_c0 (dir_c1 hg _) _)

lemma lap_support (hg : ContDiff ℝ 2 g) : tsupport (lap g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra he
  apply hx
  have h : x ∉ tsupport (fderiv ℝ g) := fun h => he (tsupport_fderiv_subset ℝ h)
  simp [lap,dir2 hg,fderiv_of_notMem_tsupport ℝ h]

lemma c1_ibp (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (v : E) :
    (∫ x, f x * dirD v g x) = - ∫ x, dirD v f x * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=v) (f:=f) (g:=g)
    ?_ ?_ ?_ (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  · exact (dir_smooth hf v).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.continuous hc
  · exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (dir_c0 hg v) (dir_compact hc v)
  · exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hc

theorem c2_ibp (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : (∫ x, f x * lap g x) = ∫ x, lap f x * g x := by
  simp only [lap,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum,integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [c1_ibp hf (dir_c1 hg _) (dir_compact hc _) _,
      c1_ibp (dir_smooth hf _) (hg.of_le (by norm_num)) hc _,neg_neg]
  · intro i _
    exact (dir_smooth (dir_smooth hf _) _).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.continuous hc
  · intro i _
    exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (dir_c0 (dir_c1 hg _) _) (dir_compact (dir_compact hc _) _)

theorem c2_fundamental (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    (∫ x, kernel x * lap g x) = g 0 := by
  have h := outer_limit (lap_c0 hg) (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (lap_support hg))
  apply tendsto_nhds_unique h
  refine (concentrating mass_integrable mass_total hg.continuous hc).congr' ?_
  filter_upwards with j
  rw [c2_ibp (scaled_smooth j) hg hc]
  simp only [lap,twice_eq (scaled_smooth j), ← scaled_lap,basis]

lemma c1_shift (hg : ContDiff ℝ 1 g) (v z : E) :
    dirD v (fun x => g (x+z)) = fun x => dirD v g (x+z) := by
  funext x
  have h := ((hg.differentiable (by simp) (x+z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).add_const z))
  unfold dirD
  rw [show fderiv ℝ (fun y => g (y+z)) x = _ from h.fderiv]
  rfl

theorem c2_shifted (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (z : E) :
    (∫ x, kernel (x-z) * lap g x) = g z := by
  have hd : ContDiff ℝ 2 (fun x : E => g (x+z)) := by fun_prop
  have hs : HasCompactSupport (fun x : E => g (x+z)) := hc.comp_homeomorph (Homeomorph.addRight z)
  have h := c2_fundamental hd hs
  have he : ∀ x, lap (fun y => g (y+z)) x = lap g (x+z) := by
    intro x
    unfold lap
    apply Finset.sum_congr rfl
    intro i _
    rw [c1_shift (hg.of_le (by norm_num)),c1_shift (dir_c1 hg _)]
  simp only [he,zero_add] at h
  rw [← integral_add_right_eq_self (fun x => kernel (x-z) * lap g x) (μ:=volume) z]
  simpa using h

theorem compact_reproduce (hg : ContDiff ℝ 2 g)
    (hu : tsupport g ⊆ closedBall 0 (1/4)) {z : E} (hz : ‖z‖ ≤ 1/4) :
    localized (lap g) z = g z := by
  have hc := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hu
  rw [← c2_shifted hg hc z]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport (lap g)
  · have hu' := hu (lap_support hg hx)
    rw [mem_closedBall,dist_zero_right] at hu'
    have hh : ‖z-x‖ ≤ 1/2 := by linarith [norm_sub_le z x]
    have h : cut (z-x) = 1 := cut.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right]; exact hh)
    rw [h,one_mul,mul_comm,kernel,kernel,norm_sub_rev]
  simp [image_eq_zero_of_notMem_tsupport hx]

#print axioms compact_reproduce
end PolarVolumes.Spatial

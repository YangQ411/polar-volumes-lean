import Results.CSpaceSmooth
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution RealInnerProductSpace
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
variable {V W : Set Z} {χ φ : Z → ℝ}

open Metric
variable {O : Set Z}

lemma mollifier (r : ℝ) (hr : 0 < r) :
    ∃ ψ : ℕ → ContDiffBump (0:Z),
      (∀ n, Test (closedBall (0:Z) r) ((ψ n).normed volume)) ∧
      (∀ n, (∫ z, ‖(ψ n).normed volume z‖) = 1) ∧
      Tendsto (fun n => (ψ n).rOut) atTop (𝓝 0) ∧
      ∀ n, (ψ n).rOut ≤ 2 * (ψ n).rIn := by
  let t := fun n : ℕ => r * (1 / ((n:ℝ) + 1))
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  let ψ := fun n : ℕ => (⟨t n / 2,t n,half_pos (ht n),half_lt_self (ht n)⟩ : ContDiffBump (0:Z))
  refine ⟨ψ,?_,?_,?_,?_⟩
  · intro n
    refine ⟨(ψ n).contDiff_normed,(ψ n).hasCompactSupport_normed,?_⟩
    rw [ContDiffBump.tsupport_normed_eq]
    apply closedBall_subset_closedBall
    change r * (1 / ((n:ℝ) + 1)) ≤ r
    exact mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).mpr (by simp))
  · intro n
    simp_rw [Real.norm_eq_abs,abs_of_nonneg ((ψ n).nonneg_normed _)]
    exact (ψ n).integral_normed
  · simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul r
  · intro n
    change t n ≤ 2 * (t n / 2)
    exact le_of_eq (by ring)

lemma pairing_tendsto (ho : IsOpen V) (hi : O ⊆ V) (u : Scalar V)
    {ψ : ℕ → ContDiffBump (0:Z)} (hr : Tendsto (fun n => (ψ n).rOut) atTop (𝓝 0))
    (hb : ∀ n, (ψ n).rOut ≤ 2 * (ψ n).rIn) :
    ∀ᵐ x ∂volume.restrict O, Tendsto (fun n => pairing u ((ψ n).normed volume) x)
      atTop (𝓝 (u x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=ψ) hr (Eventually.of_forall hb) ((zero_mem ho u).locallyIntegrable (by norm_num))
  apply ae_mono (Measure.restrict_mono hi (le_refl volume))
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem ho.measurableSet] with x hx hx'
  rw [indicator_of_mem hx'] at hx
  refine hx.congr (fun n => ?_)
  rw [convolution_eq_swap,pairing]
  apply integral_congr_ae
  filter_upwards with y
  change (ψ n).normed volume (x-y) * V.indicator ⇑u y = _
  rw [← (ψ n).normed_neg (x-y),neg_sub,mul_comm]

lemma approx_domain (hop : IsOpen W) (hk : IsCompact (closure O)) (hi : closure O ⊆ W) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ O, ∀ z ∈ closedBall (0:Z) r,
      ∀ h ∈ ball (0:Z) r, z + (x+h) ∈ W := by
  obtain ⟨δ,hδ,hd⟩ := hk.exists_cthickening_subset_open hop hi
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x hx z hz h hh
  apply hd
  apply mem_cthickening_of_dist_le _ x _ _ (subset_closure hx)
  rw [dist_eq_norm,show z + (x+h) - x = z+h by abel]
  rw [mem_closedBall,dist_zero_right] at hz
  rw [mem_ball,dist_zero_right] at hh
  exact (norm_add_le z h).trans (by linarith)

lemma ball_cutoff {r : ℝ} (hr : 0 < r) :
    ∃ χ : Z → ℝ, Test (ball (0:Z) r) χ ∧ χ 0 = 1 := by
  let c : ContDiffBump (0:Z) := ⟨(r/2)/2,r/2,half_pos (half_pos hr),half_lt_self (half_pos hr)⟩
  refine ⟨c,⟨c.contDiff,c.hasCompactSupport,?_⟩,?_⟩
  · rw [c.tsupport_eq]
    exact closedBall_subset_ball (half_lt_self hr)
  exact c.one_of_mem_closedBall (mem_closedBall_self c.rIn_pos.le)

theorem approx_derivatives (ho : IsOpen V) (hv : volume V ≠ ⊤) (hw : W ⊆ V)
    (hop : IsOpen W) (hk : IsCompact (closure O)) (hi : closure O ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ) (u : Scalar V), Seven W B u →
      ∃ f : ℕ → Z → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
        (∀ n (l : List Idx), l.length ≤ 3 → ∀ x ∈ O, ‖mixed l (f n) x‖ ≤ C * B) ∧
        (∀ᵐ x ∂volume.restrict O, Tendsto (fun n => f n x) atTop (𝓝 (u x))) ∧
        ∀ (l : List Idx) (v : Scalar V), Spatial W u l v →
          ∀ᵐ x ∂volume.restrict O, Tendsto (fun n => mixed l (f n) x) atTop (𝓝 (v x)) := by
  obtain ⟨r,hr,h⟩ := approx_domain hop hk hi
  obtain ⟨χ,hχ,h1⟩ := ball_cutoff hr
  obtain ⟨ψ,ht,hn,hψ,hb⟩ := mollifier r hr
  obtain ⟨C,hC,hc⟩ := test_bound ho hv isOpen_ball hχ h1
  have how := subset_closure.trans hi
  have hov := how.trans hw
  refine ⟨C,hC,?_⟩
  intro B u hu
  refine ⟨fun n => pairing u ((ψ n).normed volume),fun n => pairing_smooth ho u (ht n),
    fun n l hl x hx => hc W B u hu _ _ (ht n) (hn n) x (h x hx) l hl,
    pairing_tendsto ho hov u hψ hb,?_⟩
  intro l v hd
  have hj := pairing_tendsto ho hov v hψ hb
  have he : ∀ᵐ x ∂volume.restrict O, x ∈ closure O :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  filter_upwards [hj,he] with x hx hx'
  apply hx.congr'
  have hxW := hi hx'
  obtain ⟨a,ha,hax⟩ := Metric.isOpen_iff.mp hop x hxW
  filter_upwards [hψ.eventually (gt_mem_nhds ha)] with n hn'
  have ht' : Test (closedBall (0:Z) (ψ n).rOut) ((ψ n).normed volume) :=
    ⟨(ψ n).contDiff_normed,(ψ n).hasCompactSupport_normed,(ψ n).tsupport_normed_eq.subset⟩
  refine (mixed_spatial ho ht' l hd x ?_).symm
  intro z hz
  apply hax
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
  rw [mem_closedBall,dist_zero_right] at hz
  exact hz.trans_lt hn'

theorem approx_seven (ho : IsOpen V) (hv : volume V ≠ ⊤) (hw : W ⊆ V)
    (hop : IsOpen W) (hk : IsCompact (closure O)) (hi : closure O ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ) (u : Scalar V), Seven W B u →
      ∃ f : ℕ → Z → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
        (∀ n (l : List Idx), l.length ≤ 3 → ∀ x ∈ O, ‖mixed l (f n) x‖ ≤ C * B) ∧
        ∀ᵐ x ∂volume.restrict O, Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
  obtain ⟨C,hC,h⟩ := approx_derivatives ho hv hw hop hk hi
  refine ⟨C,hC,?_⟩
  intro B u hu
  obtain ⟨f,hf,hb,ht,_⟩ := h B u hu
  exact ⟨f,hf,hb,ht⟩

#print axioms pairing_tendsto
#print axioms approx_derivatives
#print axioms approx_seven
end PolarVolumes.LocalLift.Sobolev.Dirichlet

import Results.HomogeneousBridge
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open Area Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable {K U : Set Z} {f : Z → ℝ}

/-- The cutoff and convolution proofs from RealizeSmooth adapted to the four real chart coordinates. -/
lemma cutoff_c1 (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ g : Z → ℝ, HasCompactSupport g ∧ ContDiff ℝ 1 g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨V,hv,hkv,hvu,hcv⟩ := exists_open_between_and_isCompact_closure hk ho hku
  obtain ⟨W,hw,hkw,hwv⟩ := hk.exists_isOpen_closure_subset (hv.mem_nhdsSet.2 hkv)
  obtain ⟨χ,hχ,_,hsp,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=1) hv isClosed_closure hwv
  have hc : HasCompactSupport χ := by rw [hasCompactSupport_def,hsp]; exact hcv
  refine ⟨χ * f,hc.mul_right,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closure V
    · exact hχ.contDiffAt.mul (hf x (hvu hx))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    have hn : y ∉ Function.support χ := by rw [hsp]; exact fun h => hy (subset_closure h)
    simp [Function.notMem_support.mp hn]
  · intro x hx
    filter_upwards [hw.mem_nhds (hkw hx)] with y hy
    simp [(h1 y).mp (subset_closure hy)]

theorem compact_smoothing (hk : IsCompact K) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Z → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K,
      dist (g x) (f x) ≤ ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε := by
  have hd := hf.continuous_fderiv one_ne_zero
  have hu : UniformContinuousOn (fun x => (f x, fderiv ℝ f x)) (cthickening 1 K) :=
    hk.cthickening.uniformContinuousOn_of_continuous (hf.continuous.prodMk hd).continuousOn
  obtain ⟨δ,hδ,h⟩ := uniformContinuousOn_iff.mp hu ε he
  let r := min 1 δ
  have hr : 0 < r := lt_min zero_lt_one hδ
  let φ : ContDiffBump (0 : Z) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let g := φ.normed volume ⋆[L,volume] f
  have hφ : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left L hφ hf.continuous.locallyIntegrable,?_⟩
  intro x hx
  have h' (y : Z) (hy : y ∈ ball x φ.rOut) :
      dist (f y) (f x) ≤ ε ∧ dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ ε := by
    have hr' : dist y x < min 1 δ := hy
    have he' := h _ (mem_cthickening_of_dist_le _ x _ _ hx (lt_min_iff.mp hr').1.le)
      _ (self_subset_cthickening _ hx) (lt_min_iff.mp hr').2
    exact max_le_iff.mp he'.le
  refine ⟨φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    (fun y hy => (h' y hy).1),?_⟩
  unfold g
  rw [(hc.hasFDerivAt_convolution_right L hφ.continuous.locallyIntegrable hf x).fderiv]
  exact φ.dist_normed_convolution_le hd.aestronglyMeasurable (fun y hy => (h' y hy).2)


variable {V : Set Z}

lemma rep_uniform (ho : IsOpen V) (hk : IsCompact K) (hi : V ⊆ K)
    {u : ℕ → Z → ℝ} (hu : ∀ n, Continuous (u n)) (hf : Continuous f)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hp : ∀ n, 0 ≤ e n)
    (h : ∀ n, ∀ x ∈ K, dist (u n x) (f x) ≤ e n) : RepLimit V u f := by
  have hm : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hi).trans_lt hk.measure_lt_top⟩
  have hl {g : Z → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict V) := by
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
    apply MemLp.of_bound hg.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact hM x (hi hx)
  let m := fun n => (hl (hu n)).toLp _
  let v := (hl hf).toLp _
  refine ⟨m,v,fun n => (hl (hu n)).coeFn_toLp,(hl hf).coeFn_toLp,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  let c := (measureUnivNNReal (volume.restrict V) : ℝ) ^ (ENNReal.toReal 2)⁻¹
  have ht : Tendsto (fun n => c * e n) atTop (𝓝 0) := by simpa using he.const_mul c
  refine squeeze_zero (fun n => dist_nonneg) ?_ ht
  intro n
  rw [dist_eq_norm]
  apply Lp.norm_le_of_ae_bound (hp n)
  filter_upwards [ae_restrict_mem ho.measurableSet,Lp.coeFn_sub (m n) v,
    (hl (hu n)).coeFn_toLp,(hl hf).coeFn_toLp] with x hx ha hb hc
  change m n x = u n x at hb
  change v x = f x at hc
  rw [ha,Pi.sub_apply,hb,hc,← dist_eq_norm]
  exact h n x (hi hx)

theorem compact_approx (ho : IsOpen V) (hk : IsCompact K) (hi : V ⊆ K)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ u, ApproxJet V u f (fun i z => realGrad f z i) := by
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  choose u hu hb using fun n => compact_smoothing hk hf hc (hp n)
  have hd (i : Idx) : Continuous (fun z => realGrad f z i) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨u,hu,hf.continuous.stronglyMeasurable,fun i => (hd i).stronglyMeasurable,
    rep_uniform ho hk hi (fun n => (hu n).continuous) hf.continuous he
      (fun n => (hp n).le) (fun n x hx => (hb n x hx).1),?_⟩
  intro i
  have ht : Tendsto (fun n => e n * ‖axis i‖) atTop (𝓝 0) := by
    simpa using he.mul_const ‖axis i‖
  refine rep_uniform ho hk hi (fun n =>
    ((hu n).continuous_fderiv (by simp)).clm_apply continuous_const)
    (hd i) ht (fun n => mul_nonneg (hp n).le (norm_nonneg _)) ?_
  intro n z hz
  unfold realGrad
  rw [dist_eq_norm,← sub_apply]
  apply le_trans ((fderiv ℝ (u n) z - fderiv ℝ f z).le_opNorm _)
  exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (hb n z hz).2) (norm_nonneg _)

theorem local_approx (ho : IsOpen V) (hk : IsCompact K) (hi : V ⊆ K)
    (hU : IsOpen U) (hkU : K ⊆ U) (hf : ∀ z ∈ U, ContDiffAt ℝ 1 f z) :
    ∃ (k : Z → ℝ) (v : ℕ → Z → ℝ),
      (∀ x ∈ K, k =ᶠ[𝓝 x] f) ∧ ApproxJet V v k (fun i z => realGrad k z i) := by
  obtain ⟨k,hc,hd,hg⟩ := cutoff_c1 hk hU hkU hf
  obtain ⟨v,hv⟩ := compact_approx ho hk hi hd hc
  exact ⟨k,v,hg,hv⟩

theorem translated_strong_minus_local (ho : IsOpen V) (hk : IsCompact K) (hi : V ⊆ K)
    (hU : IsOpen U) (hkU : K ⊆ U) (hf : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    {χ : Z → ℝ} (ht : Test V χ) {C : Z → Block} {x G : Scalar V}
    {u : ℕ → Z → ℝ} (hu : StrongLift V C x G u) :
    ∃ d : Idx → Scalar V, WeakFirst x d ∧ WeakDiv C d G ∧
      ∀ᶠ h in 𝓝 (0:Z), ∃ y : zeroSpace V,
        (⇑(y.val none) =ᵐ[volume.restrict V] fun z =>
          (x (move χ h z) - f (move χ h z)) - (x z - f z)) ∧
        ∀ i, ⇑(y.val (some i)) =ᵐ[volume.restrict V] fun z =>
          movedGrad χ h (fun j z => d j z - realGrad f z j) i z - (d i z - realGrad f z i) := by
  obtain ⟨k,v,hk',hv⟩ := local_approx ho hk hi hU hkU hf
  obtain ⟨d,hx,hg,ha⟩ := translated_strong_minus_approx ho ht hu hv
  refine ⟨d,hx,hg,?_⟩
  filter_upwards [ha,localized_translation ht] with h hh hT
  obtain ⟨T,hT,_,_,_,_,hp,_⟩ := hT
  rw [hT] at hp
  obtain ⟨y,hm,hd⟩ := hh
  have hin (z : Z) (hz : z ∈ V) : move χ h z ∈ K := hi (hp.symm.subset hz)
  refine ⟨y,?_,?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet,hm] with z hz he
    rw [he,(hk' z (hi hz)).eq_of_nhds,(hk' _ (hin z hz)).eq_of_nhds]
  intro i
  filter_upwards [ae_restrict_mem ho.measurableSet,hd i] with z hz he
  simp only [he,movedGrad,realGrad,(hk' z (hi hz)).fderiv_eq,(hk' _ (hin z hz)).fderiv_eq]

#print axioms translated_strong_minus_local
#print axioms compact_approx
#print axioms local_approx
end PolarVolumes.LocalLift.Sobolev.Dirichlet

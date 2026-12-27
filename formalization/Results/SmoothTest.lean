import Results.QuadrantDescent
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UniformSpace.HeineCantor
noncomputable section
namespace PolarVolumes.LocalLift.Axis
open Filter Set Topology Real
open scoped ContDiff

def clip (δ x : ℝ) := δ + x * smoothTransition (2 + 4*x/δ)
def inward (δ : ℝ) (x : XY) : XY := (clip δ x.1,clip δ x.2)
def test (f : XY → ℝ) (δ : ℝ) : XY → ℝ := down f ∘ inward δ

lemma clip_pos {δ : ℝ} (h : 0 < δ) (x : ℝ) : 0 < clip δ x := by
  unfold clip
  by_cases hx : 2 + 4*x/δ ≤ 0
  · rw [smoothTransition.zero_of_nonpos hx,mul_zero,add_zero]
    exact h
  by_cases hx' : 0 ≤ x
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hx' (smoothTransition.nonneg _))
  have hu := mul_le_mul_of_nonpos_left (smoothTransition.le_one (2 + 4*x/δ)) (le_of_not_ge hx')
  have hv := (lt_div_iff₀ h).mp (show -2 < 4*x/δ by linarith)
  linarith

lemma clip_near {δ x : ℝ} (h : 0 < δ) (hx : 0 ≤ x) :
    clip δ =ᶠ[𝓝 x] fun t => δ + t := by
  have he : 1 < 2 + 4*x/δ := by have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hx) h.le; linarith
  have hc : Continuous (fun t : ℝ => 2 + 4*t/δ) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with t ht
  simp only [clip,smoothTransition.one_of_one_le (le_of_lt ht),mul_one]

lemma clip_smooth (δ : ℝ) : ContDiff ℝ ∞ (clip δ) := by
  unfold clip
  exact contDiff_const.add (contDiff_id.mul (smoothTransition.contDiff.comp
    (contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _))))

variable {f : XY → ℝ}

theorem test_smooth (hf : ContDiff ℝ ∞ f) (he : parity f) {δ : ℝ} (h : 0 < δ) :
    ContDiff ℝ ∞ (test f δ) := by
  apply (down_smooth hf he).comp_contDiff
  · exact ((clip_smooth δ).comp contDiff_fst).prodMk ((clip_smooth δ).comp contDiff_snd)
  · exact fun x => ⟨(clip_pos h _).le,(clip_pos h _).le⟩

lemma test_pair (hf : ContDiff ℝ ∞ f) (he : parity f) {δ : ℝ} (h : 0 < δ) (x : XY) (hx : x ∈ closedQ) :
    (test f δ x,fderiv ℝ (test f δ) x) =
      (down f ((δ,δ)+x),gradient f ((δ,δ)+x)) := by
  have ev : inward δ =ᶠ[𝓝 x] fun y => (δ,δ) + y := by
    filter_upwards [(clip_near h hx.1).comp_tendsto continuousAt_fst,
      (clip_near h hx.2).comp_tendsto continuousAt_snd] with p u v
    exact Prod.ext u v
  have e : (δ,δ) + x ∈ openQ := ⟨add_pos_of_pos_of_nonneg h hx.1,add_pos_of_pos_of_nonneg h hx.2⟩
  have a : HasFDerivAt (inward δ) (ContinuousLinearMap.id ℝ XY) x :=
    ((hasFDerivAt_id x).const_add ((δ,δ):XY)).congr_of_eventuallyEq ev
  have d := (down_open hf he ((δ,δ)+x) e)
  have ex : inward δ x = (δ,δ) + x := ev.eq_of_nhds
  rw [← ex] at d
  have z := (d.comp x a).fderiv
  unfold test
  rw [z, Function.comp_apply, ex]
  rfl

theorem smooth_test_approx (hf : ContDiff ℝ ∞ f) (he : parity f) {K : Set XY}
    (hc : IsCompact K) (hk : K ⊆ closedQ) :
    TendstoUniformlyOn (fun δ x => (test f δ x,fderiv ℝ (test f δ) x))
      (fun x => (down f x,gradient f x)) (𝓝[>] 0) K := by
  have hg : Continuous (gradient f) :=
    ((down_cont (sx_smooth hf)).smul continuous_const).add
      ((down_cont (sy_smooth hf)).smul continuous_const)
  let F := fun x => (down f x,gradient f x)
  have cf : Continuous F := (down_cont hf).prodMk hg
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hu : TendstoUniformlyOn (fun δ x => F ((δ,δ)+x)) F (𝓝 (0:ℝ)) K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have c : Continuous (Function.uncurry (fun (δ : ℝ) (p : K) => F ((δ,δ)+p.val))) :=
      cf.comp ((continuous_fst.prodMk continuous_fst).add (continuous_subtype_val.comp continuous_snd))
    simpa [Function.comp_def,show ((0,0) : XY) = 0 by rfl] using
      Continuous.tendstoUniformly (fun (δ : ℝ) (p : K) => F ((δ,δ)+p.val)) c 0
  have ht : TendstoUniformlyOn (fun δ x => F ((δ,δ)+x)) F (𝓝[>] 0) K :=
    fun u hu' => (hu u hu').filter_mono nhdsWithin_le_nhds
  apply ht.congr
  exact eventually_nhdsWithin_of_forall fun δ h x hx => (test_pair hf he h x (hk hx)).symm

#print axioms test_smooth
#print axioms smooth_test_approx
end PolarVolumes.LocalLift.Axis

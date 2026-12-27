import Results.EnergyTests
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable {K U : Set Plane} {f : Plane → ℝ}

lemma cutoff_c1 (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ g : Plane → ℝ, HasCompactSupport g ∧ ContDiff ℝ 1 g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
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
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K,
      dist (g x) (f x) ≤ ε ∧ dist (fderiv ℝ g x) (fderiv ℝ f x) ≤ ε := by
  have hd := hf.continuous_fderiv one_ne_zero
  have hu : UniformContinuousOn (fun x => (f x, fderiv ℝ f x)) (cthickening 1 K) :=
    hk.cthickening.uniformContinuousOn_of_continuous (hf.continuous.prodMk hd).continuousOn
  obtain ⟨δ,hδ,h⟩ := uniformContinuousOn_iff.mp hu ε he
  let r := min 1 δ
  have hr : 0 < r := lt_min zero_lt_one hδ
  let φ : ContDiffBump (0 : Plane) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let g := φ.normed volume ⋆[L,volume] f
  have hφ : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left L hφ hf.continuous.locallyIntegrable,?_⟩
  intro x hx
  have h' (y : Plane) (hy : y ∈ ball x φ.rOut) :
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

#print axioms cutoff_c1
#print axioms compact_smoothing
end PolarVolumes.LocalLift
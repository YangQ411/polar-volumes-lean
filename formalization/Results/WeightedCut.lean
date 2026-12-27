import Results.WeightedBochner
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set
open scoped ContDiff

structure Cut where
  θ : Plane → ℝ
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  bound : ∀ x, θ x ∈ Icc (0:ℝ) 1
  one : θ 0 = 1

lemma cut_exists : Nonempty Cut := by
  obtain ⟨θ,_,hc,hs,hb,he⟩ := exists_contDiff_tsupport_subset
    (n:=⊤) (univ_mem : (Set.univ : Set Plane) ∈ 𝓝 0)
  exact ⟨⟨θ,hs,hc,fun x => hb (mem_range_self x),he⟩⟩

namespace Cut
variable (C : Cut)

def test (r : ℝ) (x : Plane) := C.θ (r • x)

lemma smooth_test (r : ℝ) : ContDiff ℝ ∞ (C.test r) :=
  C.smooth.comp (show ContDiff ℝ ∞ (fun x : Plane => r • x) by fun_prop)

lemma support_test {r : ℝ} (hr : 0 < r) : HasCompactSupport (C.test r) :=
  C.compact.comp_smul hr.ne'

lemma D_test (r : ℝ) (i : I) (x : Plane) :
    D i (C.test r) x = r * D i C.θ (r • x) := by
  let L : Plane →L[ℝ] Plane := r • ContinuousLinearMap.id ℝ Plane
  have h := (C.smooth.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  change fderiv ℝ (C.θ ∘ L) x (e i) = r * fderiv ℝ C.θ (L x) (e i)
  rw [h.fderiv]
  simp [L]

lemma compact_D (i : I) : HasCompactSupport (D i C.θ) :=
  (C.compact.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L (e i)) rfl

lemma partial_zero {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hi : Integrable f) (i : I) :
    Tendsto (fun r => ∫ x, C.test r x * D i f x) (𝓝[>] 0) (𝓝 0) := by
  have dc := (D_inf C.smooth i).continuous
  obtain ⟨B,hb⟩ := dc.norm.bddAbove_range_of_hasCompactSupport
    ((C.compact_D i).comp_left norm_zero)
  have bd (x : Plane) : ‖D i C.θ x‖ ≤ B := hb (mem_range_self _)
  have h : Tendsto (fun r : ℝ => ∫ x, D i (C.test r) x * f x) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun r : ℝ => ‖r‖ * B * ∫ x, ‖f x‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).norm.mul_const B).mul_const (∫ x, ‖f x‖)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ t
    refine Eventually.of_forall fun r => ?_
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
    exact Eventually.of_forall (fun x => by
      rw [D_test,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _))
        (norm_nonneg _))
  apply Tendsto.congr' _ (show Tendsto (fun r : ℝ => -(∫ x, D i (C.test r) x * f x))
      (𝓝[>] 0) (𝓝 0) by simpa using h.neg)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc := C.support_test (show 0 < r from hr)
  have hs := C.smooth_test r
  have hc' : HasCompactSupport (D i (C.test r)) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L (e i)) rfl
  symm
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v:=e i) (f:=C.test r) (g:=f)
    (((D_inf hs i).continuous.mul hf.continuous).integrable_of_hasCompactSupport hc'.mul_right)
    ((hs.continuous.mul (D_inf hf i).continuous).integrable_of_hasCompactSupport hc.mul_right)
    ((hs.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)

lemma div_cont {F : VF} (hf : Smooth F) : Continuous (div F) :=
  (D_inf (hf 0) 0).continuous.add (D_inf (hf 1) 1).continuous

lemma div_zero {F : VF} (hf : Smooth F) (hi : ∀ i, Integrable (F i)) :
    Tendsto (fun r => ∫ x, C.test r x * div F x) (𝓝[>] 0) (𝓝 0) := by
  have h := (C.partial_zero (hf 0) (hi 0) 0).add (C.partial_zero (hf 1) (hi 1) 1)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc := C.support_test (show 0 < r from hr)
  have ht (i) : Integrable (fun x => C.test r x * D i (F i) x) :=
    ((C.smooth_test r).continuous.mul (D_inf (hf i) i).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  simp only [div,mul_add,integral_add (ht 0) (ht 1)]

lemma integrate {f : Plane → ℝ} (hf : Integrable f) :
    Tendsto (fun r => ∫ x, C.test r x * f x) (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) _ _ hf.norm
  · refine Eventually.of_forall fun x => ?_
    have a : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 (0:Plane)) := by
      simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul_const x)
    have h := C.smooth.continuous.continuousAt.tendsto.comp a
    rw [C.one] at h
    simpa [test,Function.comp_def] using h.mul_const (f x)
  · exact Eventually.of_forall fun r =>
      (C.smooth_test r).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun x => ?_
    have hb : C.test r x ∈ Icc (0:ℝ) 1 := C.bound _
    rw [norm_mul,Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2

end Cut

theorem integrated_div {F : VF} (hf : Smooth F) (hi : ∀ i, Integrable (F i))
    (hd : Integrable (div F)) : (∫ x, div F x) = 0 := by
  obtain ⟨C⟩ := cut_exists
  exact tendsto_nhds_unique (C.integrate hd) (C.div_zero hf hi)

/-- An integrable smooth flux cannot have nonzero continuous nonnegative
divergence. No integrability of derivatives is imposed. -/
theorem no_source {F : VF} (hf : Smooth F) (hi : ∀ i, Integrable (F i))
    (hn : ∀ x, 0 ≤ div F x) (x : Plane) : div F x = 0 := by
  obtain ⟨C⟩ := cut_exists
  obtain ⟨θ,_,hc,hs,hb,he⟩ := exists_contDiff_tsupport_subset
    (n:=⊤) (univ_mem : (Set.univ : Set Plane) ∈ 𝓝 x)
  let g := fun y => θ y * div F y
  have cg : Continuous g := hs.continuous.mul (Cut.div_cont hf)
  have ig := cg.integrable_of_hasCompactSupport (μ:=volume) hc.mul_right
  have le : (∫ y, g y) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (C.integrate ig) (C.div_zero hf hi)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have it {u : Plane → ℝ} (hu : Continuous u) :
        Integrable (fun y => C.test r y * u y) :=
      ((C.smooth_test r).continuous.mul hu).integrable_of_hasCompactSupport
        (C.support_test hr').mul_right
    apply integral_mono (it cg) (it (Cut.div_cont hf))
    intro y
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hn y) (hb (mem_range_self y)).2) (C.bound _).1
  by_contra hx
  have gpos : g x ≠ 0 := by simpa only [g,he,one_mul] using hx
  exact (not_lt_of_ge le) (integral_pos_of_integrable_nonneg_ne_zero cg ig
    (fun y => mul_nonneg (hb (mem_range_self y)).1 (hn y)) gpos)

end PolarVolumes.Gap
end
import Results.PolarArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
namespace PolarVolumes.Truncation
open MeasureTheory Set Area
open scoped ENNReal
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

/-- Ordered as height followed by dual planar coordinates. The inequalities
are the pairings with the primitive vectors (1,p_i). -/
def trunc (z : Plane) (a : ℝ) : Set (ℝ × Plane) :=
  {u | u.1 + dot z u.2 ≤ a ∧ ∀ i, 0 ≤ u.1 + dot (F.p i) u.2}

/-- The sheared coordinates are (s,y) with s = h + z⋅y. -/
def sectionBody (z : Plane) (a : ℝ) : Set (ℝ × Plane) :=
  {u | u.1 ≤ a ∧ ∀ i, dot (F.p i - z) (-u.2) ≤ u.1}

omit [Fintype ι] [Nonempty ι] in
lemma trunc_closed (z : Plane) (a : ℝ) : IsClosed (trunc F z a) := by
  simp only [trunc,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_le ?_ continuous_const) (isClosed_iInter fun i =>
    isClosed_le continuous_const ?_)
  all_goals unfold dot; fun_prop

omit [Fintype ι] [Nonempty ι] in
lemma section_closed (z : Plane) (a : ℝ) : IsClosed (sectionBody F z a) := by
  simp only [sectionBody,ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_le continuous_fst continuous_const) (isClosed_iInter fun i =>
    isClosed_le ?_ continuous_fst)
  unfold dot
  fun_prop

omit [Fintype ι] [Nonempty ι] in
lemma height_translation (z : Plane) (a : ℝ) (y : Plane) :
    ((fun h => (h,y)) ⁻¹' trunc F z a) =
    ((fun h => h + dot z y) ⁻¹' ((fun s => (s,y)) ⁻¹' sectionBody F z a)) := by
  ext h
  simp only [mem_preimage,trunc,sectionBody,mem_ofPred_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  simp only [dot,Pi.sub_apply,Pi.neg_apply]
  constructor <;> intro he <;> linarith

omit [Fintype ι] [Nonempty ι] in
theorem shear (z : Plane) (a : ℝ) :
    volume (trunc F z a) = volume (sectionBody F z a) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (trunc_closed F z a).measurableSet,
    Measure.prod_apply_symm (section_closed F z a).measurableSet]
  apply lintegral_congr
  intro y
  rw [height_translation,measure_preimage_add_right]

open scoped Pointwise

omit [Fintype ι] [Nonempty ι] in
theorem positive_section (z : Plane) (a s : ℝ) (hs : s ∈ Ioc 0 a) :
    Prod.mk s ⁻¹' sectionBody F z a = (-s) • F.translatedPolar z := by
  rw [F.polar_eq]
  ext y
  constructor
  · rintro ⟨_,h⟩
    refine ⟨s⁻¹ • (-y),?_,?_⟩
    · intro i
      rw [dot_smul,inv_mul_le_iff₀ hs.1,mul_one]
      exact h i
    · change (-s) • (s⁻¹ • (-y)) = y
      rw [smul_smul,neg_mul,mul_inv_cancel₀ hs.1.ne',neg_smul,one_smul,neg_neg]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨hs.2,fun i => ?_⟩
    simp only [neg_smul,neg_neg,dot_smul]
    exact mul_le_of_le_one_right hs.1.le (hw i)

omit [Fintype ι] [Nonempty ι] in
lemma nonnegative_height (z : Plane) (hz : z ∈ F.body) (a s : ℝ) (y : Plane)
    (hy : (s,y) ∈ sectionBody F z a) : 0 ≤ s := by
  have k : ∀ i, dot (F.p i) (-y) ≤ s + dot z (-y) := by
    intro i
    have h : dot (F.p i-z) (-y) ≤ s := hy.2 i
    rw [Fan.dot_sub] at h
    linarith
  linarith only [F.bounded_on_body k z hz]

omit [Fintype ι] [Nonempty ι] in
theorem slice_measure (z : Plane) (hz : z ∈ F.body) (a s : ℝ) (hs : s ≠ 0) :
    volume (Prod.mk s ⁻¹' sectionBody F z a) =
    (Ioc 0 a).indicator (fun t => ENNReal.ofReal (t^2)) s * volume (F.translatedPolar z) := by
  by_cases h : s ∈ Ioc 0 a
  · rw [positive_section F z a s h, Measure.addHaar_smul, indicator_of_mem h]
    simp only [Plane,Module.finrank_pi,Fintype.card_fin,neg_sq,abs_of_nonneg (sq_nonneg s)]
  · have he : Prod.mk s ⁻¹' sectionBody F z a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact h ⟨lt_of_le_of_ne (nonnegative_height F z hz a s y hy) hs.symm,hy.1⟩
    rw [he,measure_empty,indicator_of_notMem h,zero_mul]

lemma height_integral (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ s in Ioc 0 a, ENNReal.ofReal (s^2)) = ENNReal.ofReal (a^3/3) := by
  have hi : IntegrableOn (fun s : ℝ => s^2) (Ioc 0 a) volume :=
    (continuous_pow 2).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun s => sq_nonneg s),
    ← intervalIntegral.integral_of_le ha,integral_pow]
  norm_num

omit [Fintype ι] [Nonempty ι] in
theorem cone_measure (z : Plane) (hz : z ∈ F.body) (a : ℝ) (ha : 0 ≤ a) :
    volume (trunc F z a) =
      ENNReal.ofReal (a^3/3) * volume (F.translatedPolar z) := by
  rw [shear F,Measure.volume_eq_prod,Measure.prod_apply (section_closed F z a).measurableSet]
  have he : (fun s => volume (Prod.mk s ⁻¹' sectionBody F z a)) =ᵐ[volume]
      (fun s => (Ioc 0 a).indicator (fun t => ENNReal.ofReal (t^2)) s *
        volume (F.translatedPolar z)) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with s hs
    exact slice_measure F z hz a s hs
  have hm : Measurable ((Ioc 0 a).indicator (fun t => ENNReal.ofReal (t^2))) :=
    (continuous_pow 2).measurable.ennreal_ofReal.indicator measurableSet_Ioc
  rw [lintegral_congr_ae he,lintegral_mul_const _ hm,lintegral_indicator measurableSet_Ioc,
    height_integral a ha]

lemma polar_finite (z : Plane) (hz : z ∈ interior F.body) :
    volume (F.translatedPolar z) < ∞ := by
  rw [F.polar_eq,F.volume_polar z ((F.interior_iff z).mp hz)]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem cone_finite (z : Plane) (hz : z ∈ interior F.body) (a : ℝ) (ha : 0 ≤ a) :
    volume (trunc F z a) < ∞ := by
  rw [cone_measure F z (interior_subset hz) a ha]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (polar_finite F z hz)

omit [Fintype ι] [Nonempty ι] in
theorem cone_real (z : Plane) (hz : z ∈ interior F.body) (a : ℝ) (ha : 0 ≤ a) :
    (volume (trunc F z a)).toReal = a^3/3 * F.polarArea z := by
  rw [cone_measure F z (interior_subset hz) a ha,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

omit [Fintype ι] [Nonempty ι] in
/-- The unit-height truncation in the singularity volume formula. -/
theorem unit_factor (z : Plane) (hz : z ∈ interior F.body) :
    6 * (volume (trunc F z 1)).toReal = 2 * F.polarArea z := by
  rw [cone_real F z hz 1 (by norm_num)]
  ring

def metricCut (z : Plane) :=
  {u : ℝ × Plane | 3 * u.1 + dot ((3:ℝ) • z) u.2 ≤ 1/2 ∧ ∀ i, 0 ≤ u.1 + dot (F.p i) u.2}

omit [Fintype ι] [Nonempty ι] in
theorem metric_eq (z : Plane) : metricCut F z = trunc F z (1/6) := by
  ext u
  simp only [metricCut,trunc,mem_ofPred_eq,dot,Pi.smul_apply]
  apply and_congr_left
  intro _
  simp only [smul_eq_mul]
  constructor <;> intro h <;> linarith

open scoped Real

omit [Fintype ι] [Nonempty ι] in
/-- The sphere ratio scaling for the MSY truncation. The geometric
identification with the link volume is an additional obligation. -/
theorem metric_factor (z : Plane) (hz : z ∈ interior F.body) :
    6 * (2*π)^3 * (volume (metricCut F z)).toReal / π^3 = 2 * F.polarArea z / 27 := by
  rw [metric_eq, cone_real F z hz (1/6) (by norm_num)]
  have hp := Real.pi_ne_zero
  field_simp
  ring

theorem boundary_polar_infinite (z : Plane) (hz : z ∈ frontier F.body) :
    volume (F.translatedPolar z) = ∞ := by
  have hc : IsClosed F.body := (finite_range F.p).isClosed_convexHull ℝ
  have hm := (F.mem_body_iff z).mp (hc.closure_eq ▸ hz.1)
  have hn : ¬ ∀ i, 0 < F.slack i z := fun h => hz.2 ((F.interior_iff z).mpr h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have h0 : F.slack i z = 0 := le_antisymm (not_lt.mp hi) (hm i)
  let d := F.slack (F.prev i) z + 1
  have hd : 0 < d := by unfold d; linarith [hm (F.prev i)]
  let q := d⁻¹ • F.u (F.prev i)
  have hq : 0 < wedge q (F.u i) := by
    have eq : wedge q (F.u i) = d⁻¹ * wedge (F.u (F.prev i)) (F.u i) := by
      simp [q,wedge]; ring
    rw [eq]
    exact mul_pos (inv_pos.mpr hd) (F.pos i)
  have sup (j k : ι) : dot (F.p j-z) (F.u k) ≤ F.slack k z := by
    rw [Fan.dot_sub,Fan.slack]
    linarith [F.support k j]
  by_contra hfin
  let t := 2 * ((volume (F.translatedPolar z)).toReal + 1) / wedge q (F.u i)
  have ht : 0 < t := by unfold t; positivity
  have sub : tri q (t • F.u i) ⊆ F.translatedPolar z := by
    rw [F.polar_eq]
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩ j
    change dot (F.p j-z) (a • q + b • (t • F.u i)) ≤ 1
    rw [dot_add, dot_smul (F.p j-z) q a, dot_smul (F.p j-z) (t • F.u i) b,
      dot_smul (F.p j-z) (F.u i) t]
    have leq : dot (F.p j-z) q ≤ 1 := by
      rw [show q = d⁻¹ • F.u (F.prev i) from rfl,dot_smul,inv_mul_le_iff₀ hd,mul_one]
      unfold d
      linarith [sup j (F.prev i)]
    have nz : t * dot (F.p j-z) (F.u i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.le ((sup j i).trans h0.le)
    linarith [mul_nonpos_of_nonneg_of_nonpos hb nz,mul_le_of_le_one_right ha leq]
  have le := measure_mono (μ := volume) sub
  have eq : wedge q (t • F.u i) = t * wedge q (F.u i) := by
    simp [wedge]; ring
  rw [tri_vol,eq,abs_of_pos (mul_pos ht hq),ENNReal.ofReal_le_iff_le_toReal hfin] at le
  have hcut : t * wedge q (F.u i) = 2*((volume (F.translatedPolar z)).toReal + 1) :=
    div_mul_cancel₀ _ hq.ne'
  linarith

theorem boundary_cone_infinite (z : Plane) (hz : z ∈ frontier F.body) (a : ℝ) (ha : 0 < a) :
    volume (trunc F z a) = ∞ := by
  have hc : IsClosed F.body := (finite_range F.p).isClosed_convexHull ℝ
  rw [cone_measure F z (hc.closure_eq ▸ hz.1) a ha.le,boundary_polar_infinite F z hz,
    ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')]

/-- On the full closed slice, the extended volume of a positive-height cut
has exactly the same minimum and equality cases as the interior polar area.
Infinite values on the boundary stay in the extended reals. -/
theorem minimum_transfer (z : Plane) (hz : z ∈ interior F.body) (a : ℝ) (ha : 0 < a)
    (hm : ∀ w ∈ interior F.body, F.polarArea z ≤ F.polarArea w ∧
      (F.polarArea z = F.polarArea w ↔ w = z)) :
    ∀ w ∈ F.body, volume (trunc F z a) ≤ volume (trunc F w a) ∧
      (volume (trunc F z a) = volume (trunc F w a) ↔ w = z) := by
  intro w hw
  have hfin := cone_finite F z hz a ha.le
  by_cases hi : w ∈ interior F.body
  · have hfin' := cone_finite F w hi a ha.le
    have he := hm w hi
    have hpos : 0 < a^3/3 := by positivity
    rw [← ENNReal.toReal_le_toReal hfin.ne hfin'.ne,
      ← ENNReal.toReal_eq_toReal_iff' hfin.ne hfin'.ne,
      cone_real F z hz a ha.le,cone_real F w hi a ha.le,
      mul_le_mul_iff_right₀ hpos,mul_right_inj' hpos.ne']
    exact he
  · have hf : w ∈ frontier F.body := ⟨subset_closure hw,hi⟩
    rw [boundary_cone_infinite F w hf a ha]
    exact ⟨le_top,iff_of_false hfin.ne (by rintro rfl; contradiction)⟩

#print axioms cone_measure
#print axioms cone_finite
#print axioms unit_factor
#print axioms metric_factor
#print axioms boundary_cone_infinite
#print axioms minimum_transfer

end PolarVolumes.Truncation


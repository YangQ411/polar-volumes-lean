import Results.HomogeneousTranslation
import Results.HomogeneousSpace
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000
variable {V : Set Z} {χ : Z → ℝ}

theorem jac_smooth (ht : Test V χ) :
    ContDiff ℝ ∞ (fun p : Z × Z => jac χ p.1 p.2) := by
  have hd := ht.smooth.fderiv_right (m:=∞) (by simp)
  exact contDiff_const.add
    (((ContinuousLinearMap.smulRightL ℝ Z Z).contDiff.comp (hd.comp contDiff_snd)).clm_apply
      contDiff_fst)

lemma det_id : (ContinuousLinearMap.id ℝ Z).det = 1 := LinearMap.det_id

lemma jac_zero (z : Z) : jac χ 0 z = ContinuousLinearMap.id ℝ Z := by
  ext x
  simp [jac]

lemma jac_fixed (h : Z) {z : Z} (hz : z ∉ tsupport χ) :
    jac χ h z = ContinuousLinearMap.id ℝ Z := by
  ext x
  simp [jac,fderiv_of_notMem_tsupport ℝ hz]

theorem det_bounds (ht : Test V χ) :
    ∀ᶠ h in 𝓝 (0:Z), ∀ z, (jac χ h z).det ∈ Ioo (1/2 : ℝ) 2 := by
  have hd : Continuous (fun p : Z × Z => (jac χ p.1 p.2).det) :=
    ContinuousLinearMap.continuous_det.comp (jac_smooth ht).continuous
  have he : ∀ᶠ h in 𝓝 (0:Z), ∀ z ∈ tsupport χ, (jac χ h z).det ∈ Ioo (1/2 : ℝ) 2 := by
    apply IsCompact.eventually_forall_of_forall_eventually ht.compact
    intro z _
    apply hd.continuousAt.eventually
    exact isOpen_Ioo.mem_nhds (by norm_num [jac_zero,det_id])
  filter_upwards [he] with h hh
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact hh _ hz
  rw [jac_fixed h hz,det_id]
  norm_num

theorem move_change_variables (ho : IsOpen V) (ht : Test V χ) :
    ∀ᶠ h in 𝓝 (0:Z), ∀ g : Z → ℝ,
      (∫ z in V, g z) = ∫ z in V, (jac χ h z).det * g (move χ h z) := by
  filter_upwards [localized_translation ht,det_bounds ht] with h hh hb
  obtain ⟨T,hT,_,_,_,_,_,hi⟩ := hh
  rw [hT] at hi
  have inj : Function.Injective (move χ h) := hT ▸ T.injective
  intro g
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet
    (fun z _ => (move_deriv ht h z).hasFDerivWithinAt) inj.injOn g
  rw [hi] at he
  refine he.trans (integral_congr_ae (Eventually.of_forall (fun z => ?_)))
  simp only [abs_of_pos (lt_trans (by norm_num) (hb z).1),smul_eq_mul]

theorem translated_core (ht : Test V χ) (h : Z) {u : Z → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ v : zeroSpace V, (⇑(v.val none) =ᵐ[volume.restrict V] fun z => u (move χ h z) - u z) ∧
      ∀ i, ⇑(v.val (some i)) =ᵐ[volume.restrict V] fun z =>
        fderiv ℝ u (move χ h z) (jac χ h z (axis i)) - realGrad u z i := by
  let w := fun z => u (move χ h z) - u z
  have hw : Test V w := test_difference ht h hu
  let v : Ambient V := WithLp.toLp 2 (fun
    | none => hw.memLp.toLp _
    | some i => (hw.partial i).memLp.toLp _)
  have hm : v ∈ Core V := ⟨w,hw,hw.memLp.coeFn_toLp,fun i => (hw.partial i).memLp.coeFn_toLp⟩
  refine ⟨⟨v,subset_closure hm⟩,hw.memLp.coeFn_toLp,fun i => ?_⟩
  refine (hw.partial i).memLp.coeFn_toLp.trans (Eventually.of_forall (fun z => ?_))
  have hd := hu.differentiable (by simp)
  have he := (((hd (move χ h z)).hasFDerivAt.comp z (move_deriv ht h z)).sub
    (hd z).hasFDerivAt).fderiv
  unfold realGrad
  change fderiv ℝ (u ∘ move χ h - u) z (axis i) = _
  rw [he]
  rfl

theorem move_L2 (ho : IsOpen V) (ht : Test V χ) :
    ∀ᶠ h in 𝓝 (0:Z), ∀ g : Z → ℝ, StronglyMeasurable g →
      MemLp g 2 (volume.restrict V) →
      MemLp (fun z => g (move χ h z)) 2 (volume.restrict V) ∧
        (∫ z in V, (g (move χ h z))^2) ≤ 2 * ∫ z in V, (g z)^2 := by
  filter_upwards [localized_translation ht,det_bounds ht,move_change_variables ho ht]
    with h hh hb hcv
  obtain ⟨T,hT,hd,_,_,_,_,hi⟩ := hh
  rw [hT] at hi hd
  have inj : Function.Injective (move χ h) := hT ▸ T.injective
  intro g hg hg2
  have hm : StronglyMeasurable (fun z => g (move χ h z)) :=
    hg.comp_measurable hd.continuous.measurable
  let G := fun z => (g z)^2
  let H := fun z => (jac χ h z).det * G (move χ h z)
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ho.measurableSet
    (fun z _ => (move_deriv ht h z).hasFDerivWithinAt) inj.injOn G
  rw [hi] at he
  have hH : Integrable H (volume.restrict V) := by
    refine (he.mp hg2.integrable_sq).congr ?_
    filter_upwards with z
    simp only [H,abs_of_pos (lt_trans (by norm_num) (hb z).1),smul_eq_mul]
  have hle : ∀ z, G (move χ h z) ≤ 2 * H z := by
    intro z
    have hz : 0 ≤ G (move χ h z) := sq_nonneg _
    unfold H
    nlinarith only [mul_le_mul_of_nonneg_right (hb z).1.le hz]
  have h2 := hH.const_mul (2:ℝ)
  have hj : Integrable (fun z => G (move χ h z)) (volume.restrict V) := by
    apply h2.mono' (hm.pow 2).aestronglyMeasurable
    filter_upwards with z
    change ‖G (move χ h z)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G (move χ h z) from sq_nonneg _)]
    exact hle z
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj,?_⟩
  change _ ≤ 2 * ∫ z in V, G z
  rw [hcv G,← integral_const_mul]
  exact integral_mono hj h2 hle

#print axioms move_L2
#print axioms det_bounds
#print axioms move_change_variables
#print axioms translated_core

end PolarVolumes.LocalLift.Sobolev.Dirichlet

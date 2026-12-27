import Results.WeakPathOperator
import Results.LiftEnergy
import Results.LiftElliptic
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

abbrev Z := Fin 2 → ℂ
abbrev Idx := Fin 2 × Fin 2
abbrev Scalar (V : Set Z) := Lp ℝ 2 (volume.restrict V)
def domain (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (s : Set Plane) := liftPoint T q₀ ⁻¹' s

variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)

theorem lift_smooth : ContDiff ℝ ∞ (liftPoint T q₀) := by
  have h : ContDiff ℝ ∞ (fromCorner T q₀) :=
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const
  exact h.comp y_smooth

include hs in
theorem domain_open : IsOpen (domain T q₀ s) := hs.preimage (lift_smooth T q₀).continuous

include hs hK in
theorem pull_ae {P : Plane → Prop} (h : ∀ᵐ q ∂volume.restrict K, P q) :
    ∀ᵐ z ∂volume.restrict (domain T q₀ s), P (liftPoint T q₀ z) :=
  liftPoint_ae T q₀ hs.measurableSet (ae_mono (Measure.restrict_mono hK le_rfl) h)

include hs hK in
theorem pull_mem (f : Model.L K ℝ) :
    MemLp (⇑f ∘ liftPoint T q₀) 2 (volume.restrict (domain T q₀ s)) := by
  apply MemLp.comp_of_map _ (liftPoint_measurable T q₀).aemeasurable
  rw [domain,liftPoint_restrict T q₀ hs.measurableSet]
  exact ((Lp.memLp f).mono_measure (Measure.restrict_mono hK le_rfl)).smul_measure
    ENNReal.ofReal_ne_top

def pullLinear (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K) :
    Model.L K ℝ →ₗ[ℝ] Scalar (domain T q₀ s) where
  toFun f := (pull_mem T q₀ hs hK f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (pull_mem T q₀ hs hK (f+g)).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_add ((pull_mem T q₀ hs hK f).toLp _) ((pull_mem T q₀ hs hK g).toLp _)).symm)
    filter_upwards [pull_ae T q₀ hs hK (Lp.coeFn_add f g),
      (pull_mem T q₀ hs hK f).coeFn_toLp,(pull_mem T q₀ hs hK g).coeFn_toLp] with z hz hf hg
    simp only [Function.comp_apply,Pi.add_apply,hf,hg]
    exact hz
  map_smul' c f := by
    apply Lp.ext
    refine (pull_mem T q₀ hs hK (c • f)).coeFn_toLp.trans (EventuallyEq.trans ?_
      (Lp.coeFn_smul c ((pull_mem T q₀ hs hK f).toLp _)).symm)
    filter_upwards [pull_ae T q₀ hs hK (Lp.coeFn_smul c f),
      (pull_mem T q₀ hs hK f).coeFn_toLp] with z hz hf
    simp only [Function.comp_apply,Pi.smul_apply,hf]
    exact hz

theorem pull_bound (f : Model.L K ℝ) :
    ‖pullLinear T q₀ hs hK f‖^2 ≤ areaFactor T * ‖f‖^2 := by
  have hi := (Lp.memLp f).integrable_sq
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,← pow_two]
  have h := liftPoint_integral T q₀ hs.measurableSet (fun q => f q ^ 2)
    (hi.mono_measure (Measure.restrict_mono hK le_rfl)).aestronglyMeasurable
  rw [smul_eq_mul] at h
  refine le_trans (le_of_eq (Eq.trans (integral_congr_ae ?_) h)) ?_
  · filter_upwards [(pull_mem T q₀ hs hK f).coeFn_toLp] with z hz using congrArg (· ^ 2) hz
  exact mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono hK le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) hi) (areaFactor_pos T).le

def pull (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K) :
    Model.L K ℝ →L[ℝ] Scalar (domain T q₀ s) :=
  (pullLinear T q₀ hs hK).mkContinuous (Real.sqrt (areaFactor T)) fun f => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (areaFactor_pos T).le]
    exact pull_bound T q₀ hs hK f

theorem pull_value (f : Model.L K ℝ) :
    ⇑(pull T q₀ hs hK f) =ᵐ[volume.restrict (domain T q₀ s)] ⇑f ∘ liftPoint T q₀ :=
  (pull_mem T q₀ hs hK f).coeFn_toLp

#print axioms pull
#print axioms pull_bound
#print axioms pull_value
end PolarVolumes.LocalLift.Sobolev
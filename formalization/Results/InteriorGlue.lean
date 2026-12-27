import Results.InteriorOrbit
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {K s : Set Plane} {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane}

def sectionRoot (T : Plane ≃ₗ[ℝ] Plane) (q₀ q : Plane) : Z :=
  fun i => ((Real.sqrt (4 * corner T q₀ q i) : ℝ) : ℂ)

lemma sectionRoot_cont : Continuous (sectionRoot T q₀) := by
  have h : Continuous (corner T q₀) := T.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)
  unfold sectionRoot
  fun_prop

lemma lift_sectionRoot {q : Plane} (hq : q ∈ sector T q₀) :
    liftPoint T q₀ (sectionRoot T q₀ q) = q := by
  have h : y (sectionRoot T q₀ q) = corner T q₀ q := by
    funext i
    change ‖((Real.sqrt (4 * corner T q₀ q i) : ℝ) : ℂ)‖^2 / 4 = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg (by norm_num) (hq i))]
    ring
  simp only [liftPoint,h,fromCorner,corner,LinearEquiv.symm_apply_apply,sub_add_cancel]

lemma in_sector (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (z : Z) :
    liftPoint T q₀ z ∈ sector T q₀ := by
  rw [sector,mem_preimage,corner_lift]
  exact y_quadrant z

theorem descend (hs : IsOpen s) {f : Model.L K ℝ} {u : Z → ℝ}
    (hc : ContinuousOn u (domain T q₀ s))
    (he : u =ᵐ[volume.restrict (domain T q₀ s)] ⇑f ∘ liftPoint T q₀) :
    ContinuousOn (u ∘ sectionRoot T q₀) (s ∩ sector T q₀) ∧
      u ∘ sectionRoot T q₀ =ᵐ[volume.restrict (s ∩ sector T q₀)] f := by
  have hd : ContinuousOn (u ∘ sectionRoot T q₀) (s ∩ sector T q₀) := by
    apply hc.comp sectionRoot_cont.continuousOn
    intro q hq
    change liftPoint T q₀ (sectionRoot T q₀ q) ∈ s
    rw [lift_sectionRoot hq.2]
    exact hq.1
  refine ⟨hd,?_⟩
  have hm := (hd.aestronglyMeasurable (μ:=volume) (hs.measurableSet.inter (sector_measurable T q₀))).aemeasurable
  refine hm.ae_eq_mk.trans ?_
  apply (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr (areaFactor_pos T)).ne').mp
  rw [← liftPoint_restrict T q₀ hs.measurableSet]
  apply (ae_map_iff (liftPoint_measurable T q₀).aemeasurable
    (measurableSet_eq_fun hm.measurable_mk (Lp.stronglyMeasurable f).measurable)).mpr
  filter_upwards [liftPoint_ae T q₀ hs.measurableSet hm.ae_eq_mk,he,
    ae_restrict_mem (domain_open T q₀ hs).measurableSet] with z hz hv hw
  exact hz.symm.trans ((continuous_fiber hs hc he hw
    (lift_sectionRoot (in_sector T q₀ z)).symm).symm.trans hv)

theorem compatible {t : Set Plane} {T' : Plane ≃ₗ[ℝ] Plane} {q₁ : Plane}
    (hs : IsOpen s) (ht : IsOpen t)
    (hK : s ∩ sector T q₀ = s ∩ K) (hL : t ∩ sector T' q₁ = t ∩ K)
    {f : Model.L K ℝ} {u v : Z → ℝ} (hc : ContinuousOn u (domain T q₀ s))
    (hd : ContinuousOn v (domain T' q₁ t))
    (he : u =ᵐ[volume.restrict (domain T q₀ s)] ⇑f ∘ liftPoint T q₀)
    (hj : v =ᵐ[volume.restrict (domain T' q₁ t)] ⇑f ∘ liftPoint T' q₁)
    {z w : Z} (hz : z ∈ domain T q₀ s) (hw : w ∈ domain T' q₁ t)
    (heq : liftPoint T q₀ z = liftPoint T' q₁ w) : u z = v w := by
  obtain ⟨hv,ha⟩ := descend ht hd hj
  have hi : (s ∩ t) ∩ sector T q₀ ⊆ t ∩ sector T' q₁ := by
    rw [hL]
    exact fun q hq => ⟨hq.1.2,((hK ▸ (show q ∈ s ∩ sector T q₀ from ⟨hq.1.1,hq.2⟩)) :
      q ∈ s ∩ K).2⟩
  have hp : MapsTo (liftPoint T q₀) (domain T q₀ (s ∩ t)) (t ∩ sector T' q₁) :=
    fun x hx => hi ⟨hx,in_sector _ _ x⟩
  have hu : domain T q₀ (s ∩ t) ⊆ domain T q₀ s := fun x hx => hx.1
  have hq : EqOn u ((v ∘ sectionRoot T' q₁) ∘ liftPoint T q₀) (domain T q₀ (s ∩ t)) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ (domain_open T q₀ (hs.inter ht))
      (hc.mono hu) (hv.comp (lift_smooth T q₀).continuous.continuousOn hp)
    filter_upwards [ae_mono (Measure.restrict_mono hu le_rfl) he,
      liftPoint_ae T q₀ (hs.inter ht).measurableSet
        (ae_mono (Measure.restrict_mono hi le_rfl) ha.symm)] with x h₁ h₂ using h₁.trans h₂
  have hx : z ∈ domain T q₀ (s ∩ t) := ⟨hz,heq.symm ▸ (show liftPoint T' q₁ w ∈ t from hw)⟩
  refine (hq hx).trans ?_
  simp only [Function.comp_apply,heq]
  exact (continuous_fiber ht hd hj hw (lift_sectionRoot (in_sector T' q₁ w)).symm).symm

#print axioms descend
#print axioms compatible
end PolarVolumes.LocalLift.Sobolev
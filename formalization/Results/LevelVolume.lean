import Results.LevelParam

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ENNReal Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

def box : Set Domain := univ ×ˢ angles

theorem box_meas : MeasurableSet box :=
  MeasurableSet.univ.prod (MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico)

def levelMeasure (c : ChartConclusion v z S) (P : Patch v) : Measure (level c.choose) :=
  (((volume : Measure Domain).restrict box).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-S.ψ x.1)/12))).map (paramLevel c P)

theorem levelMeasure_eq : levelMeasure c P = levelMeasure c Q := by
  unfold levelMeasure
  rw [funext (paramLevel_eq c P Q)]

theorem levelMeasure_apply {B : Set (level c.choose)} (hB : MeasurableSet B) :
    levelMeasure c P B = ∫⁻ x in paramLevel c P ⁻¹' B ∩ box,
      ENNReal.ofReal (Real.exp (-S.ψ x.1)/12) := by
  rw [levelMeasure,Measure.map_apply (paramLevel_cont c P).measurable hB,
    withDensity_apply _ (hB.preimage (paramLevel_cont c P).measurable),
    Measure.restrict_restrict (hB.preimage (paramLevel_cont c P).measurable)]

variable (e : Coord ≃L[ℝ] Domain)

theorem change_inj {B : Set (level c.choose)} (h : B ⊆ (chart c cov hp P a).source) :
    InjOn (changeChart c cov hp P a e) (paramLevel c P ⁻¹' B ∩ box) := by
  intro x hx y hy he
  have hq := (chart c cov hp P a).injOn (h hx.1) (h hy.1) (e.injective he)
  exact chart_inj S z P hx.2 hy.2 (congrArg Subtype.val hq)

theorem lift_local (x : Domain) (hx : paramLevel c P x ∈ (chart c cov hp P a).source) :
    liftChart c cov hp P a e ∘ changeChart c cov hp P a e =ᶠ[𝓝 x] param S z P := by
  let C := chart c cov hp P a
  filter_upwards [(paramLevel_cont c P).continuousAt.eventually
    (C.open_source.eventually_mem hx)] with t ht
  change P.read (C.symm (e.symm (e (C (paramLevel c P t))))).val = _
  rw [e.symm_apply_apply,C.left_inv ht,read_paramLevel]

def levelWeight (u : Domain) :=
  weight (normalizedMetric (c.choose ∘ P.write)) (liftChart c cov hp P a e) u

theorem levelMeasure_in_chart {B : Set (level c.choose)} (hB : MeasurableSet B)
    (h : B ⊆ (chart c cov hp P a).source) :
    levelMeasure c P B = ∫⁻ y in changeChart c cov hp P a e '' (paramLevel c P ⁻¹' B ∩ box),
      ENNReal.ofReal (levelWeight c cov hp P a e y) := by
  have hM := (hB.preimage (paramLevel_cont c P).measurable).inter box_meas
  rw [levelMeasure_apply c P hB]
  unfold levelWeight
  rw [weight_image _ _ _ hM (change_inj c cov hp P a e h)
    (fun x hx => change_diff c cov hp P a e x (h hx.1)) (fun _ _ => lift_diff c cov hp P a e _)]
  refine setLIntegral_congr_fun hM fun x hx => ?_
  have hw := lift_local c cov hp P a e x (h hx.1)
  have ht := weight_formula S z P c.choose_spec.2.2.2.2.1
    (fun y hy => (c.choose_spec.2.2.2.2.2 P y hy).1) x
  rw [← ht]
  unfold weight
  rw [hw.eq_of_nhds,hw.fderiv_eq]

theorem image_eq_ae {B : Set (level c.choose)} (h : B ⊆ (chart c cov hp P a).source) :
    changeChart c cov hp P a e '' (paramLevel c P ⁻¹' B ∩ box) =ᵐ[volume]
      e '' ((chart c cov hp P a) '' B) := by
  let C := chart c cov hp P a
  have hn : ∀ᵐ y ∂volume, y ∉ e '' (C '' (C.source ∩ omitted c.choose)) :=
    ae_iff.mpr (by simp only [not_not,ofPred_mem_eq]; exact model_null e (Section.omitted_chart_null (Section.potential_data cov c) hp P a))
  filter_upwards [hn] with y hy
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,hx.1,rfl⟩,rfl⟩
  rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
  have hr : q.val ∈ Transfer.regularOrbit v := by
    by_contra hn'
    exact hy ⟨_,⟨_,⟨h hq,hn'⟩,rfl⟩,rfl⟩
  obtain ⟨x,hx,he⟩ := (coordinates S z P c.choose_spec.2.2.2.2.1).surjOn
    (show q.val ∈ {t | t ∈ Transfer.regularOrbit v ∧ 2*c.choose t = 1} from ⟨hr,q.property⟩)
  have hx' : paramLevel c P x = q := Subtype.ext he
  refine ⟨x,⟨show paramLevel c P x ∈ B by rwa [hx'],hx⟩,?_⟩
  rw [changeChart,hx']

theorem chart_volume {B : Set (level c.choose)} (hB : MeasurableSet B)
    (h : B ⊆ (chart c cov hp Q a).source) :
    levelMeasure c P B = ∫⁻ y in e '' ((chart c cov hp Q a) '' B),
      ENNReal.ofReal (levelWeight c cov hp Q a e y) := by
  rw [levelMeasure_eq c P Q,levelMeasure_in_chart c cov hp Q a e hB h,
    Measure.restrict_congr_set (image_eq_ae c cov hp Q a e h)]


theorem level_chart_density :
    ChartDensity (Section.potential_data cov c) hp (levelMeasure c P) := by
  intro Q a B h hn
  let C := chart c cov hp Q a
  let N := toMeasurable volume (C '' B)
  let g := C.source.piecewise C (fun _ => (0 : Coord))
  have hg : Measurable g := C.continuousOn_toFun.measurable_piecewise
    continuous_const.continuousOn C.open_source.measurableSet
  let T := C.source ∩ g ⁻¹' N
  have ht : MeasurableSet T := C.open_source.measurableSet.inter
    ((measurableSet_toMeasurable _ _).preimage hg)
  have hb : B ⊆ T := by
    intro x hx
    refine ⟨h hx,show g x ∈ N from ?_⟩
    rw [show g x = C x from Set.piecewise_eq_of_mem _ _ _ (h hx)]
    exact subset_toMeasurable _ _ (mem_image_of_mem C hx)
  apply measure_mono_null hb
  erw [chart_volume c cov hp P Q a modelEquiv ht inter_subset_left]
  have hN : volume N = 0 := (measure_toMeasurable _).trans hn
  have hC : volume (C '' T) = 0 := by
    apply measure_mono_null _ hN
    rintro _ ⟨x,hx,rfl⟩
    exact (show g x = C x from Set.piecewise_eq_of_mem _ _ _ hx.1) ▸ (show g x ∈ N from hx.2)
  erw [Measure.restrict_eq_zero.mpr (model_null modelEquiv hC),lintegral_zero_measure]

#print axioms chart_volume
#print axioms level_chart_density
end PolarVolumes.Analytic.LinkIntegral

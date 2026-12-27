import Results.AreaChange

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

theorem weight_image (G : W → W →L[ℝ] W →L[ℝ] ℝ) (p : Domain → W)
    (A : Domain → Domain) {B : Set Domain} (hB : MeasurableSet B) (inj : InjOn A B)
    (hA : ∀ x ∈ B, DifferentiableAt ℝ A x) (hp : ∀ x ∈ B, DifferentiableAt ℝ p (A x)) :
    (∫⁻ y in A '' B, ENNReal.ofReal (weight G p y)) =
    ∫⁻ x in B, ENNReal.ofReal (weight G (p ∘ A) x) := by
  rw [Measure.volume_eq_prod,lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (f := A) (f' := fderiv ℝ A) (volume.prod volume) hB
    (fun x hx => (hA x hx).hasFDerivAt.hasFDerivWithinAt) inj]
  refine setLIntegral_congr_fun hB fun x hx => ?_
  simp only [weight,Function.comp_apply,fderiv_comp x (hp x hx) (hA x hx),pullback,
    Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix]
  rw [show ∀ a b : ℝ, a*b*a = a^2*b by intros; ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]

def modelEquiv : Coord ≃L[ℝ] Domain :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Reduction.Patch.dim_coord,Module.finrank_prod]
    simp [Plane,Space])

theorem model_null (e : Coord ≃L[ℝ] Domain) {B : Set Coord} (hB : volume B = 0) :
    volume (e '' B) = 0 := by
  have h : e '' B = e.symm ⁻¹' B := by
    ext x
    refine ⟨?_,fun hx => ⟨e.symm x,hx,e.apply_symm_apply _⟩⟩
    rintro ⟨y,hy,rfl⟩
    exact show e.symm (e y) ∈ B by rwa [e.symm_apply_apply]
  rw [h]
  have : (volume : Measure Coord).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure Domain).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hh : (volume.map e.symm) B = 0 := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume.map e.symm) (volume : Measure Coord),
      Measure.smul_apply,hB,smul_zero]
  exact Measure.preimage_null_of_map_null e.symm.continuous.measurable.aemeasurable hh

def paramLevel (c : ChartConclusion v z S) (P : Patch v) (x : Domain) : level c.choose :=
  ⟨sectionMap S z P x,on_level S z P c.choose_spec.2.2.2.2.1 x.1 x.2⟩

theorem paramLevel_eq (x : Domain) : paramLevel c P x = paramLevel c Q x := by
  apply Subtype.ext
  apply Subtype.ext
  funext m
  change (P.write (P.expo _)).val m = (Q.write (Q.expo _)).val m
  rw [P.expo_character,Q.expo_character]

omit [Fintype ι] in
theorem param_cyl (x : Domain) : param S z P x ∈ cylinder := P.expo_torus _ 2

theorem read_paramLevel (x : Domain) : Q.read (paramLevel c P x).val = param S z Q x := by
  rw [paramLevel_eq c P Q]
  exact Q.read_write _ (param_cyl Q x)

theorem paramLevel_cont : Continuous (paramLevel c P) :=
  (P.write_cont.comp_continuous (param_diff S z P).continuous (param_cyl P)).subtype_mk _

abbrev chart := localChart P (Section.potential_data cov c) hp a

def liftChart (e : Coord ≃L[ℝ] Domain) (y : Domain) :=
  P.read ((chart c cov hp P a).symm (e.symm y)).val

def changeChart (e : Coord ≃L[ℝ] Domain) (x : Domain) :=
  e (chart c cov hp P a (paramLevel c P x))

theorem lift_diff (e : Coord ≃L[ℝ] Domain) :
    Differentiable ℝ (liftChart c cov hp P a e) := by
  let d := Section.potential_data cov c
  have hs (Q : Patch v) (y : W) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (Section.potential c ∘ Q.write) y :=
    (c.choose_spec.2.2.2.2.2 Q y hy).1
  have he (y : Domain) : Section.forward d hp P a (0,e.symm y) =
      ((chart c cov hp P a).symm (e.symm y)).val := Section.radial_zero _ _
  intro y
  have hq : Section.forward d hp P a (0,e.symm y) ∈ P.source := by
    rw [he]
    exact Section.writeLevel_source P d _
  have hf := Section.smooth_out d hp hs P P a (0,e.symm y) hq
  have hg : DifferentiableAt ℝ (fun t : Domain => ((0:ℝ),e.symm t)) y :=
    by fun_prop
  apply ((hf.differentiableAt (by simp)).comp y hg).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg P.read (he t).symm

theorem change_diff (e : Coord ≃L[ℝ] Domain) (x : Domain)
    (hx : paramLevel c P x ∈ (chart c cov hp P a).source) :
    DifferentiableAt ℝ (changeChart c cov hp P a e) x := by
  let d := Section.potential_data cov c
  have hs (Q : Patch v) (y : W) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (Section.potential c ∘ Q.write) y :=
    (c.choose_spec.2.2.2.2.2 Q y hy).1
  have he (t : Domain) : project d (P.write (param S z P t)) = paramLevel c P t :=
    Section.project_level d (paramLevel c P t)
  have hq : project d (P.write (param S z P x)) ∈ (chart c cov hp P a).source := by
    rwa [he]
  have ht := Section.smooth_in d hp hs P P a _ (param_cyl P x) hq
  have hv := (ht.snd.differentiableAt (by simp)).comp x (param_diff S z P x)
  apply (e.differentiableAt.comp x hv).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg e (congrArg (chart c cov hp P a) (he t).symm)

end PolarVolumes.Analytic.LinkIntegral

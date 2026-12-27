import Results.CWeakRotation
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

variable {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {s : Set Plane} {θ : Z → ℝ}

lemma rotation_embedding (t : Tor) : MeasurableEmbedding (rot t) := by
  let e : Z ≃ᵐ Z := {
    toFun := rot t
    invFun := rot t⁻¹
    left_inv := rot_left t
    right_inv := fun z => by simpa using rot_left t⁻¹ z
    measurable_toFun := (rot_volume t).measurable
    measurable_invFun := (rot_volume t⁻¹).measurable }
  exact e.measurableEmbedding

lemma rot_domain (hs : IsOpen s) (t : Tor) :
    MeasurePreserving (rot t) (volume.restrict (domain T q₀ s))
      (volume.restrict (domain T q₀ s)) := by
  have he : rot t ⁻¹' domain T q₀ s = domain T q₀ s := by
    ext z
    simp [domain,rot_proj]
  have hm := Measure.restrict_map (μ:=volume) (rot_volume t).measurable
    (domain_open T q₀ hs).measurableSet
  rw [he,(rot_volume t).map_eq] at hm
  exact ⟨(rot_volume t).measurable,hm.symm⟩

theorem avg_integral (hs : IsOpen s) (ht : Test (domain T q₀ s) θ)
    {g : Z → ℝ} {f : Plane → ℝ}
    (he : g =ᵐ[volume.restrict (domain T q₀ s)] f ∘ liftPoint T q₀)
    (hm : AEStronglyMeasurable g (volume.restrict (domain T q₀ s)))
    (hi : IntegrableOn (fun z => θ z * g z) (domain T q₀ s)) :
    (∫ z in domain T q₀ s, avg θ z * g z) = ∫ z in domain T q₀ s, θ z * g z := by
  let ν := volume.restrict (domain T q₀ s)
  let H := fun (t : Tor) (z : Z) => θ (rot t z) * g z
  let G := fun z => θ z * g z
  have hr (t : Tor) : MeasurePreserving (rot t) ν ν := rot_domain hs t
  have eq (t : Tor) : H t =ᵐ[ν] G ∘ rot t := by
    filter_upwards [he,(hr t).quasiMeasurePreserving.ae he] with z h1 h2
    simp [H,G,h2,h1,rot_proj]
  have hH : Integrable (Function.uncurry H) (μ.prod ν) := by
    have hm' : AEStronglyMeasurable (Function.uncurry H) (μ.prod ν) :=
      (ht.smooth.continuous.comp rot_cont).aestronglyMeasurable.mul hm.comp_snd
    refine (integrable_prod_iff hm').mpr ⟨Eventually.of_forall fun t =>
      ((hr t).integrable_comp_of_integrable hi).congr (eq t).symm,?_⟩
    refine (integrable_const (∫ z, ‖G z‖ ∂ν)).congr (Eventually.of_forall fun t => ?_)
    rw [← (hr t).integral_comp (rotation_embedding t) (fun z => ‖G z‖)]
    apply integral_congr_ae
    filter_upwards [eq t] with z hz using congrArg norm hz.symm
  simp only [avg,← integral_mul_const]
  rw [← integral_integral_swap (f:=H) hH]
  have h (t : Tor) : (∫ z, H t z ∂ν) = ∫ z, G z ∂ν :=
    (integral_congr_ae (eq t)).trans ((hr t).integral_comp (rotation_embedding t) G)
  change (∫ t, (∫ z, H t z ∂ν) ∂μ) = _
  simp only [h,integral_const,probReal_univ,one_smul]
  rfl

#print axioms avg_integral
end PolarVolumes.LocalLift.Sobolev.Rotation
import Results.MomentNecessity
import Results.AnalyticChart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace PolarVolumes.Transfer
open MeasureTheory Set Area Transverse ConeHessian Moment
open Analytic (W)
open PentagonToric (Vec)
open scoped ENNReal Real

variable {ι : Type} {v : ι → Vec}

def regularOrbit (v : ι → Vec) := {x : target v | ∀ m, x.val m ≠ 0}

def ChartDensity [Fintype ι] (μ : Measure (target v)) : Prop :=
  ∀ P : Analytic.Patch v, ∀ B ⊆ P.source, volume (P.read '' B) = 0 → μ B = 0

theorem omitted_null [Fintype ι] (hc : Analytic.Patch.Covering v)
    (μ : Measure (target v)) (hd : ChartDensity μ) : μ (regularOrbit v)ᶜ = 0 := by
  have hin : Function.Injective (fun P : Analytic.Patch v => (P.i,P.j,P.c)) := by
    rintro ⟨i,j,c,_,_,_,_⟩ ⟨i',j',c',_,_,_,_⟩ h
    simp at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  let : Countable (Analytic.Patch v) := Function.Injective.countable hin
  let E := fun P : Analytic.Patch v => P.source ∩ (regularOrbit v)ᶜ
  have hsub : (regularOrbit v)ᶜ ⊆ ⋃ P, E P := by
    intro x hx
    obtain ⟨P,hP⟩ := hc x
    exact mem_iUnion.mpr ⟨P,hP,hx⟩
  apply measure_mono_null hsub
  apply measure_iUnion_null
  intro P
  apply hd P _ inter_subset_left
  let N := fun i : Fin 3 => {w : W | w i = 0}
  have hn : volume (⋃ i, N i) = 0 := by
    apply measure_iUnion_null
    intro i
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℂ)) i 0
  apply measure_mono_null _ hn
  rintro _ ⟨x,⟨hx,he⟩,rfl⟩
  by_contra h
  have ha (i : Fin 3) : P.read x i ≠ 0 := fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)
  apply he
  intro m
  have hq : P.read x ∈ Analytic.cylinder := ha 2
  have eq := P.write_val (P.read x) hq
  rw [P.write_read x hx] at eq
  rw [eq]
  unfold Analytic.Patch.monomial Analytic.coeff
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ha 0)) (pow_ne_zero _ (ha 1)))
    (zpow_ne_zero _ (ha 2))

def radial : Measure ℝ := volume.withDensity (fun t : ℝ => ENNReal.ofReal (t^5))

theorem radial_mass : radial (Ioc 0 1) = ENNReal.ofReal (1/6) := by
  rw [radial,withDensity_apply _ measurableSet_Ioc]
  have hi : IntegrableOn (fun x : ℝ => x^5) (Ioc 0 1) volume :=
    (show Continuous (fun x : ℝ => x^5) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] (fun x : ℝ => x^5) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num

def ball {X : Type} (R : X → ℝ) := {x | R x ≤ 1}

theorem radial_integration {X L : Type} [MeasurableSpace X] [MeasurableSpace L]
    (μ : Measure X) (ν : Measure L) [SFinite ν] (R : X → ℝ) (hR : Measurable R)
    (κ : ℝ × L → X) (hm : Measurable κ) (hr : ∀ r > 0, ∀ l, R (κ (r,l)) = r)
    (hμ : ((radial.prod ν).restrict (Ioi 0 ×ˢ univ)).map κ = μ) :
    6 * (μ (ball R)).toReal = (ν univ).toReal := by
  have hs : MeasurableSet (ball R) := measurableSet_le hR measurable_const
  have he : κ ⁻¹' ball R ∩ (Ioi 0 ×ˢ univ) = Ioc 0 1 ×ˢ univ := by
    ext ⟨t,l⟩
    simp only [mem_inter_iff,mem_preimage,ball,mem_ofPred_eq,mem_prod,mem_Ioi,mem_Ioc,mem_univ,and_true]
    exact ⟨fun h => ⟨h.2,(hr t h.2 l) ▸ h.1⟩,fun h => ⟨by rw [hr t h.1 l]; exact h.2,h.1⟩⟩
  rw [← hμ,Measure.map_apply hm hs,Measure.restrict_apply (hs.preimage hm),he,
    Measure.prod_prod,radial_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  ring


/-- Sufficient coordinate identities for linking two presentations of the same cone measure.
No total mass, polar minimization, or rank comparison is part of these data. -/
structure VolumeData [Fintype ι] (v : ι → Vec) (z : Plane)
    (S : Solution (interior (body v z))) (L : Type) [MeasurableSpace L] where
  μ : Measure (target v)
  ν : Measure L
  finite : IsFiniteMeasure ν
  radius : target v → ℝ
  radius_meas : Measurable radius
  local_density : ChartDensity μ
  logChart : (Space × Space) → target v
  log_meas : Measurable logChart
  radius_nonneg : ∀ x, 0 ≤ radius x
  radius_sq : ∀ x θ, θ ∈ angles →
    radius (logChart (x,θ)) ^ 2 = 2 * cone z S.potential x
  dense : ((Solution.normalized.prod volume).restrict (univ ×ˢ angles)).map logChart =
    μ.restrict (regularOrbit v)
  radialChart : ℝ × L → target v
  radial_meas : Measurable radialChart
  radial_radius : ∀ r > 0, ∀ l, radius (radialChart (r,l)) = r
  polar_coords : ((radial.prod ν).restrict (Ioi 0 ×ˢ univ)).map radialChart = μ

variable [Fintype ι] {z : Plane} {S : Solution (interior (body v z))}
    {L : Type} [MeasurableSpace L] (D : VolumeData v z S L)
include D

theorem cutoff (x θ : Space) (h : θ ∈ angles) :
    D.radius (D.logChart (x,θ)) ≤ 1 ↔ cone z S.potential x ≤ 1/2 := by
  have h₁ := D.radius_sq x θ h
  have h₂ := D.radius_nonneg (D.logChart (x,θ))
  constructor <;> intro he <;> nlinarith

theorem mass (hc : Analytic.Patch.Covering v) :
    D.μ (ball D.radius) = (Solution.normalized.prod volume) (logCut z S.potential ×ˢ angles) := by
  have ha : ∀ᵐ x ∂D.μ, x ∈ regularOrbit v :=
    ae_iff.mpr (omitted_null hc D.μ D.local_density)
  have hs : MeasurableSet (ball D.radius) := measurableSet_le D.radius_meas measurable_const
  have he : D.logChart ⁻¹' ball D.radius ∩ (univ ×ˢ angles) = logCut z S.potential ×ˢ angles := by
    ext ⟨x,θ⟩
    simp only [mem_inter_iff,mem_preimage,ball,mem_ofPred_eq,mem_prod,mem_univ,true_and,logCut]
    exact ⟨fun h => ⟨(cutoff D x θ h.2).mp h.1,h.2⟩,
      fun h => ⟨(cutoff D x θ h.2).mpr h.1,h.2⟩⟩
  have h := D.dense
  rw [Measure.restrict_eq_self_of_ae_mem ha] at h
  rw [← h,Measure.map_apply D.log_meas hs,Measure.restrict_apply (hs.preimage D.log_meas),he]

theorem volume_ratio [Nonempty ι] (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) (hc : Analytic.Patch.Covering v) :
    (D.ν univ).toReal / π^3 = 2 * F.polarArea z / 27 := by
  let : IsFiniteMeasure D.ν := D.finite
  rw [← radial_integration D.μ D.ν D.radius D.radius_meas D.radialChart D.radial_meas
    D.radial_radius D.polar_coords,mass D hc]
  exact Solution.normalized_ratio v F hv z hz S

#print axioms omitted_null
#print axioms radial_integration
#print axioms volume_ratio
end PolarVolumes.Transfer

import Results.DistributionTests
noncomputable section
namespace PolarVolumes.Schauder.Newton
open MeasureTheory Filter Function Set
open scoped ContDiff Topology
set_option maxHeartbeats 470000
set_option synthInstance.maxSize 4096

def shortKernel (x : E) := cut x * kernel x

theorem compact_mul {D : Type} [TopologicalSpace D] [T2Space D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {μ : Measure D} {f g : D → ℝ}
    (h : LocallyIntegrable g μ) (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x * g x) μ := by
  simpa only [smul_eq_mul] using h.integrable_smul_left_of_hasCompactSupport hc hs

theorem short_integrable : Integrable shortKernel := by
  unfold shortKernel
  exact compact_mul (g:=kernel) (f:=⇑cut) kernel_local cut.continuous cut.hasCompactSupport

theorem kernel_product {f : E → ℝ} (hi : Integrable f) (hf : Continuous f) :
    Integrable (fun x : E × E => f x.2 * shortKernel (x.1-x.2)) (volume.prod volume) := by
  have he : Measurable shortKernel := by
    unfold shortKernel kernel
    exact cut.continuous.measurable.mul (by fun_prop)
  have hme : Measurable (fun x : E × E => f x.2 * shortKernel (x.1-x.2)) :=
    (hf.measurable.comp measurable_snd).mul (he.comp (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff' hme.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun z => (short_integrable.comp_sub_right z).const_mul (f z)),?_⟩
  change Integrable (fun z => ∫ x, ‖f z * shortKernel (x-z)‖) volume
  simp only [norm_mul,integral_const_mul]
  have hu (z : E) : (∫ x, ‖shortKernel (x-z)‖) = ∫ x, ‖shortKernel x‖ :=
    integral_sub_right_eq_self (fun y => ‖shortKernel y‖) z
  simp_rw [hu]
  exact hi.norm.mul_const _

theorem swap_potential {f g : E → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    (∫ x, localized f x * g x) = ∫ z, f z * ∫ x, shortKernel (x-z) * g x := by
  let H (x z : E) := f z * shortKernel (x-z) * g x
  have h : Integrable (uncurry H) (volume.prod volume) := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
    have k := kernel_product hi hf
    refine (k.norm.mul_const C).mono' (k.1.mul (hg.comp continuous_fst).aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖f x.2 * shortKernel (x.1-x.2) * g x.1‖ ≤ ‖f x.2 * shortKernel (x.1-x.2)‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  have hh := integral_integral_swap h
  change (∫ x, ∫ z, f z * shortKernel (x-z) * g x) = ∫ z, ∫ x, f z * shortKernel (x-z) * g x at hh
  simp only [integral_mul_const] at hh
  unfold localized
  change (∫ x, (∫ z, f z * shortKernel (x-z)) * g x) = _
  rw [hh]
  apply integral_congr_ae
  filter_upwards with z
  simp_rw [mul_assoc,integral_const_mul]

#print axioms kernel_product
#print axioms swap_potential
end PolarVolumes.Schauder.Newton

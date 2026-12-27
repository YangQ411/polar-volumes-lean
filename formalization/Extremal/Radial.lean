import Extremal.MeasureRadial
import Extremal.Polygon
noncomputable section
namespace Extremal
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Module Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold Matrix
set_option maxHeartbeats 170000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 3500
open P2B P3A

theorem ray_pos {M : Type} [TopologicalSpace M] [ChartedSpace Coord M]
    [MulAction T M] [MulAction T (ℝ × M)] {μ : ℝ × M → P6.Dual} {b u : E 3}
    {W : Finset (Z 3)} (H : Geometry μ b W) (hu : Good W u) (y : M) :
    0 < 2 * μ (inclusion y) u := by
  refine mul_pos two_pos (hu _ ?_ ?_)
  · change μ (inclusion y) ∈ {v | positive W v}
    rw [← H.out.image]
    exact mem_insert_of_mem _ (mem_range_self _)
  · intro he
    have h1 := H.reeb (inclusion y)
    rw [he,H.unit] at h1
    norm_num at h1

theorem ray_integral (a : ℝ) (ha : 0 < 2*a) :
    ENNReal.ofReal 6 * (∫⁻ s in {s : ℝ | (Real.exp s)^2*a ≤ 1/2},
      ENNReal.ofReal (Real.exp (6*s))) = ENNReal.ofReal (((2*a)^3)⁻¹) := by
  let D := {s : ℝ | (Real.exp s)^2*a ≤ 1/2}
  let f := fun s : ℝ => Real.exp (6*s)
  have mg : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have iff (s : ℝ) : s ∈ D ↔ f s ≤ ((2*a)^3)⁻¹ := by
    have exp : f s = ((Real.exp s)^2)^3 := by
      rw [← pow_mul]
      norm_num [f,← Real.exp_nat_mul]
    rw [exp,← one_div,le_div_iff₀ (by positivity),← mul_pow,← (one_pow 3 : (1:ℝ)^3 = 1),
      pow_le_pow_iff_left₀ (by positivity) zero_le_one (by norm_num)]
    change (Real.exp s)^2*a ≤ 1/2 ↔ _
    constructor <;> intro h <;> linarith
  have image : f '' D = Ioc 0 (((2*a)^3)⁻¹) := by
    ext r
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨Real.exp_pos _,(iff s).mp hs⟩
    intro hr
    have eq : f (Real.log r / 6) = r := by
      unfold f
      rw [mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0),Real.exp_log hr.1]
    exact ⟨_,(iff _).mpr (eq.symm ▸ hr.2),eq⟩
  have hf : Function.Injective f := fun x y h =>
    mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0) (Real.exp_injective h)
  have df (x : ℝ) : HasDerivAt f (Real.exp (6*x)*6) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 6).exp
  have ho := lintegral_image_eq_lintegral_abs_deriv_mul mg
    (f' := fun x => Real.exp (6*x)*6) (fun x _ => (df x).hasDerivWithinAt)
    hf.injOn (fun _ => 1)
  rw [image,setLIntegral_const,one_mul,Real.volume_Ioc,sub_zero] at ho
  rw [ho, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun mg
  intro x _
  dsimp only
  rw [mul_one,abs_of_pos (by positivity),mul_comm (Real.exp _),ENNReal.ofReal_mul (by positivity)]

variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

theorem radial {W : Finset (Z 3)} :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W →
      ∀ u, Good W u → 6 * cap (Mass.cm ν) (h.μ d) u =
        ∫ y, ((2 * h.μ d (inclusion y) u)^3)⁻¹ ∂ν := by
  let _ := h.action
  let _ := h.coneAction
  let _ := h.inhabited
  let _ := h.compact
  let _ := h.count
  let _ := h.volume.finite
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  dsimp only
  intro H u hu
  have hs : MeasurableSet {x | h.μ d x u ≤ 1/2} :=
    measurableSet_le (H.cont.clm_apply continuous_const).measurable measurable_const
  have he (y : M) :
      ENNReal.ofReal 6 * (((volume : Measure ℝ).withDensity
        (fun s => ENNReal.ofReal (Real.exp (6*s)))) {s | h.μ d (s,y) u ≤ 1/2}) =
      ENNReal.ofReal (((2 * h.μ d (inclusion y) u)^3)⁻¹) := by
    have eq : {s : ℝ | h.μ d (s,y) u ≤ 1/2} =
        {s : ℝ | (Real.exp s)^2 * h.μ d (inclusion y) u ≤ 1/2} := by
      ext s
      rw [mem_ofPred_eq,H.out.radial.hom (s,y)]
      rfl
    rw [eq,withDensity_apply _ (measurableSet_le (by fun_prop) measurable_const)]
    exact ray_integral _ (ray_pos H hu y)
  have ct : Continuous (fun y => ((2 * h.μ d (inclusion y) u)^3)⁻¹) := by
    have cp : Continuous (fun y => 2 * h.μ d (inclusion y) u) :=
      continuous_const.mul ((H.cont.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
    exact (cp.pow 3).inv₀ (fun y => pow_ne_zero _ (ray_pos H hu y).ne')
  rw [cap,Mass.cm,Measure.prod_apply_symm hs,← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 6),
    ← ENNReal.toReal_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun y => inv_nonneg.mpr
      (pow_nonneg (ray_pos H hu y).le _))) ct.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr he)
end Extremal
#print axioms Extremal.radial

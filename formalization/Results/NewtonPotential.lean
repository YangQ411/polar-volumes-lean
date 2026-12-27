import Results.NewtonIntegral
import Results.NewtonAnnuli
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem first_integral (j : ℕ) (x : E) :
    (∫ z, ‖fderiv ℝ (part j) (x-z)‖) = ((2:ℝ)⁻¹)^j * ∫ z, ‖first z‖ := by
  rw [integral_sub_left_eq_self (fun a => ‖fderiv ℝ (part j) a‖) volume]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun a => ‖first a‖) ((2:ℝ)^j) (hR:=by positivity)
  simp only [first_eq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^j)^3)]
  rw [integral_const_mul,h,smul_eq_mul,dimfour,← mul_assoc, inv_pow]
  field_simp

def costs (j : ℕ) := ((4:ℝ)⁻¹)^j * (∫ z, |profile z|) +
  ((2:ℝ)⁻¹)^j * (∫ z, ‖first z‖)

theorem costs_summable : Summable costs :=
  ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (4:ℝ)⁻¹) (by norm_num)).mul_right _).add
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_right _)

theorem costs_bound (j : ℕ) (x : E) :
    (∫ z, |part j (x-z)|) ≤ costs j ∧ (∫ z, ‖fderiv ℝ (part j) (x-z)‖) ≤ costs j := by
  rw [costs,← part_integral j x, ← first_integral j x]
  exact ⟨le_add_of_nonneg_right (integral_nonneg (fun _ => norm_nonneg _)),
    le_add_of_nonneg_left (integral_nonneg (fun _ => abs_nonneg _))⟩

theorem localized_jet {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ} {M : ℝ}, 0 ≤ M → Continuous f →
      Bound univ α M f → Jet univ α (M * C) (localized f) := by
  obtain ⟨A,hA,ha⟩ := annular_hessian
  obtain ⟨C,hC,h⟩ := convolution_potential (μ:=(volume : Measure E)) hα hα'
  let D := (1 - ((2:ℝ)^α)⁻¹)⁻¹ + C
  let T := (∑' n, costs n) + (A * (2:ℝ)^α)*D
  have hc : 0 < D := add_pos_of_nonneg_of_pos (inv_nonneg.mpr
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hα.le)))) hC
  have hn : 0 ≤ ∑' n, costs n := tsum_nonneg fun j =>
    (integral_nonneg (fun _ => abs_nonneg _)).trans ((costs_bound j 0).1)
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨T+1,by linarith,?_⟩
  intro f M hm hf hb
  have hj := h hA hm hf hf.locallyIntegrable hb costs_summable part_compact part_smooth costs_bound ha
  rw [show (fun x => ∑' n, ∫ z, f z * part n (x-z)) = localized f from
    funext (convolution_eq f hf (fun x => hb.1 x trivial)),tsum_mul_left] at hj
  have he : M * (∑' n, costs n) + (A*(M * 2^α)) * D = M * T := by unfold T; ring
  change Jet univ α (M * (∑' n, costs n) + (A*(M * 2^α)) * D) (localized f) at hj
  rw [he] at hj
  have hl : M*T ≤ M*(T+1) := by nlinarith
  constructor
  · intro x hx
    obtain ⟨a,b,c,d,e⟩ := hj.1 x hx
    exact ⟨a,b,c.trans hl,d.trans hl,e.trans hl⟩
  · intro x hx y hy
    exact (hj.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hl (by positivity))

#print axioms first_integral
#print axioms localized_jet
end PolarVolumes.Schauder.Newton

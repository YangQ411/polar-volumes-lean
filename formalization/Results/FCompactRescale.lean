import Results.FCompactScale
import Results.FCompactSphere
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

open Metric

theorem rescale_estimates (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G H : Sq ℂ), (G,H) ∈ inverseRange B →
      ∀ X : Fam ℂ, ‖X‖^2 ≤ C * (energy G H X).re ∧
        (energy G H X).re ≤ C * (traceGain G H X).re := by
  obtain ⟨C,hC,h⟩ := sphere_estimates B
  refine ⟨C,hC,?_⟩
  intro G H hgh X
  by_cases hz : X = 0
  · simp [hz,energy,pair,traceGain]
  let r := ‖X‖
  let Y := r⁻¹ • X
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hy : ‖Y‖ = 1 := by
    rw [show Y = r⁻¹ • X from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hr.ne'
  have he : r • Y = X := smul_inv_smul₀ hr.ne' _
  obtain ⟨ha,hb⟩ := h G H hgh Y hy
  constructor
  · change r^2 ≤ _
    calc
      _ = r^2 * 1 := by ring
      _ ≤ r^2 * (C * (energy G H Y).re) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by rw [mul_left_comm,← energy_scale,he]
  calc
    _ = r^2 * (energy G H Y).re := by rw [← energy_scale,he]
    _ ≤ r^2 * (C * (traceGain G H Y).re) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [mul_left_comm,← gain_scale,he]

theorem rescale_lower (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ G H P : Sq ℂ, ∀ Q X : Fam ℂ,
      (G,H) ∈ inverseRange B → ‖P‖ ≤ B → ‖Q‖ ≤ B →
      |(lower G H P Q X).re| ≤ C * (1+‖X‖^2) := by
  obtain ⟨C,hC,h⟩ := ball_lower B
  refine ⟨C,hC,?_⟩
  intro G H P Q X hgh hp hq
  let r := max 1 ‖X‖
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : 1 ≤ r := le_max_left _ _
  have hx : ‖X‖ ≤ r := le_max_right _ _
  have hs : r^2 ≤ 1+‖X‖^2 := by
    unfold r
    rcases max_choice 1 ‖X‖ with h|h <;> rw [h] <;> nlinarith
  have hq' : ‖r⁻¹ • Q‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans hq
  have hx' : ‖r⁻¹ • X‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)
  have hh := h G H P _ _ hgh hp hq' hx'
  calc
    _ = |r^2 * (lower G H P (r⁻¹ • Q) (r⁻¹ • X)).re| := by
      rw [← lower_scale,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hr.ne']
    _ = |(lower G H P (r⁻¹ • Q) (r⁻¹ • X)).re| * r^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm]
    _ ≤ _ := mul_le_mul hh hs (sq_nonneg _) hC.le

#print axioms rescale_estimates
#print axioms rescale_lower
end PolarVolumes.LocalLift.Calabi
import Results.NewtonIntegral
noncomputable section
namespace PolarVolumes.Schauder.Newton
open MeasureTheory Filter Set
open scoped ContDiff Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem mass_scaling (a : E → ℝ) (g : E → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x, (r^4 * a (r • x)) * g x) = ∫ y, a y * g (r⁻¹ • y) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun y => a y * g (r⁻¹ • y)) r (hR:=hr.le)
  simp only [inv_smul_smul₀ hr.ne',smul_eq_mul,show Module.finrank ℝ E = 4 by simp [E]] at h
  simp_rw [mul_assoc]
  rw [integral_const_mul,h]
  field_simp

theorem concentrating {a : E → ℝ} (ha : Integrable a) (ht : (∫ x, a x) = 1)
    {g : E → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun j : ℕ => ∫ x, (((2:ℝ)^j)^4 * a (((2:ℝ)^j) • x)) * g x)
      atTop (𝓝 (g 0)) := by
  have hs (j : ℕ) := mass_scaling a g (r:=(2:ℝ)^j) (by positivity)
  simp_rw [hs]
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  have lim : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := tendsto_integral_of_dominated_convergence (μ:=volume)
    (F:=fun j : ℕ => fun y => a y * g (((2:ℝ)^j)⁻¹ • y)) (f:=fun y => a y * g 0)
    (fun x => ‖a x‖ * C)
    (fun j => ha.1.mul (show Continuous (fun y : E => g (((2:ℝ)^j)⁻¹ • y)) by fun_prop).aestronglyMeasurable)
    (ha.norm.mul_const C)
    (fun j => Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (Eventually.of_forall fun x => by
      have hy : Tendsto (fun j : ℕ => ((2:ℝ)^j)⁻¹ • x) atTop (𝓝 (0:E)) := by
        simpa using lim.smul (tendsto_const_nhds (x:=x))
      exact tendsto_const_nhds.mul ((hg.tendsto _).comp hy))
  rwa [integral_mul_const,ht,one_mul] at h

#print axioms concentrating
end PolarVolumes.Schauder.Newton

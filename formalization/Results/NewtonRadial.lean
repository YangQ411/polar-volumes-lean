import Results.NewtonProfile
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 500000

def radialLap (ψ : ℝ → ℝ) (s : ℝ) := 4*s*deriv (deriv ψ) s + 8*deriv ψ s
def flux (ψ : ℝ → ℝ) (r : ℝ) := 2*r^4 * deriv ψ (r^2)
def scalarCut : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def psi (s : ℝ) := (1-scalarCut s) * (-1 / (4 * Real.pi^2 * s))
def outer (x : E) := psi (‖x‖^2)

lemma psi_smooth : ContDiff ℝ ∞ psi := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hn : s = 0
  · subst s
    refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [scalarCut.eventuallyEq_one] with t ht
    change scalarCut t = 1 at ht
    simp [psi,ht]
  exact (contDiffAt_const.sub scalarCut.contDiff.contDiffAt).mul
    (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by positivity) hn))

lemma psi_agrees {s : ℝ} (h : 1 ≤ s) : psi s = -1 / (4 * Real.pi^2 * s) := by
  have e : s ∉ Function.support (⇑scalarCut) := by
    rw [scalarCut.support_eq,mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact not_lt.mpr h
  simp [psi,show scalarCut s = 0 from not_ne_iff.mp e]

lemma flux_outside {r : ℝ} (hr : 1 < r) : flux psi r = (2*Real.pi^2)⁻¹ := by
  have hp : 1 < r^2 := by nlinarith
  have h0 : 0 < r := lt_trans zero_lt_one hr
  have he : psi =ᶠ[𝓝 (r^2)] fun t => -1 / (4*Real.pi^2*t) :=
    by filter_upwards [Ioi_mem_nhds hp] with t ht using psi_agrees (le_of_lt ht)
  have h := (hasDerivAt_const (r^2) (-1:ℝ)).fun_div
    ((hasDerivAt_id' (r^2)).const_mul (4*Real.pi^2))
    (by positivity)
  rw [flux,he.deriv_eq,h.deriv]
  have : 0 < r := by linarith
  field_simp
  ring

lemma smooth_d (ψ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (deriv ψ) :=
  ContDiff.deriv' (by simpa using hs)

lemma sqD (r : ℝ) : HasDerivAt (fun a => a ^ 2) (2*r) r := by
  simpa [Pi.pow_def] using (hasDerivAt_id' r).pow 2

lemma fourthD (r : ℝ) : HasDerivAt (fun a => 2*a ^ 4) (8*r^3) r := by
  have h := ((hasDerivAt_id' r).pow 4).const_mul 2
  norm_num at h
  convert h using 1
  ring

lemma flux_derivative (ψ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) (r : ℝ) :
    HasDerivAt (flux ψ) (r^3 * radialLap ψ (r^2)) r := by
  have h : HasDerivAt (fun t => deriv ψ (t^2)) (deriv (deriv ψ) (r^2) * (2*r)) r :=
    by
      have hc := (((smooth_d ψ hs).differentiable (by simp)) (r^2)).hasDerivAt
      have ht := HasDerivAt.comp r (h₂:=deriv ψ) (h:=fun t => t^2) hc (sqD r)
      exact ht
  rw [show r^3 * radialLap ψ (r^2) = 8*r^3 * deriv ψ (r^2) +
    2*r^4 * (deriv (deriv ψ) (r^2) * (2*r)) by unfold radialLap; ring]
  exact (fourthD r).fun_mul h

lemma radial_zero {r : ℝ} (hr : 1 < r) : radialLap psi (r^2) = 0 := by
  have h0 : 0 < r := lt_trans zero_lt_one hr
  have he : flux psi =ᶠ[𝓝 r] fun _ => (2*Real.pi^2)⁻¹ :=
    by filter_upwards [Ioi_mem_nhds hr] with x hx using flux_outside hx
  have h := (flux_derivative psi psi_smooth r).deriv
  rw [he.deriv_eq,deriv_const] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)


def mass (x : E) := radialLap psi (‖x‖^2)

theorem mass_zero {x : E} (h : 1 < ‖x‖) : mass x = 0 := radial_zero h

theorem mass_compact : HasCompactSupport mass := by
  refine (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (mass_zero h)

theorem lap_continuous : Continuous (radialLap psi) := by
  have h := smooth_d psi psi_smooth
  exact ((continuous_const.mul continuous_id).mul (smooth_d _ h).continuous).add
    (continuous_const.mul h.continuous)

theorem mass_continuous : Continuous mass :=
  lap_continuous.comp (continuous_norm.pow 2)

theorem mass_integrable : Integrable mass :=
  mass_continuous.integrable_of_hasCompactSupport mass_compact

theorem radial_integral : (∫ r in Ioi (0:ℝ), r^3 * radialLap psi (r^2)) = (2*Real.pi^2)⁻¹ := by
  have hc : Continuous (fun r : ℝ => r^3 * radialLap psi (r^2)) :=
    (continuous_id.pow 3).mul (lap_continuous.comp (continuous_id.pow 2))
  have hk : HasCompactSupport (fun r : ℝ => r^3 * radialLap psi (r^2)) := by
    refine (isCompact_closedBall (0:ℝ) 1).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    apply le_of_not_gt
    intro h
    have hz := radial_zero h
    rw [sq_abs] at hz
    exact hx (by simp [hz])
  have ht : Tendsto (flux psi) atTop (𝓝 (2*Real.pi^2)⁻¹) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr using (flux_outside hr).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => flux_derivative psi psi_smooth r)
    (hc.integrable_of_hasCompactSupport hk).integrableOn ht]
  simp [flux]

theorem mass_total : (∫ x, mass x) = 1 := by
  have hh := integral_fun_norm_addHaar (volume : Measure E)
    (fun r : ℝ => radialLap psi (r^2))
  rw [show Module.finrank ℝ E = 4 by simp [E],show (4:ℕ)-1=3 by norm_num] at hh
  simp only [smul_eq_mul,nsmul_eq_mul,Measure.real,InnerProductSpace.volume_ball_of_dim_even
    (k:=2) (by simp [E] : Module.finrank ℝ E = 2*2),radial_integral] at hh
  refine hh.trans ?_
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2/2)]
  field_simp
  norm_num

#print axioms flux_outside
#print axioms radial_zero
#print axioms mass_integrable
#print axioms mass_total
end PolarVolumes.Schauder.Newton
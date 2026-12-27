import Results.DistributionMass
import Results.DistributionTests
import Results.NewtonLimit
import Results.NewtonLaplacian
noncomputable section
namespace PolarVolumes.Schauder.Newton
open MeasureTheory Filter Set
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem fundamental {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ x, kernel x * lap g x) = g 0 := by
  have h := outer_limit (lap_cont hg) (lap_compact hg hc)
  apply tendsto_nhds_unique h
  refine (concentrating mass_integrable mass_total hg.continuous hc).congr' ?_
  filter_upwards with j
  rw [lap_ibp (scaled_smooth j) hg hc]
  simp only [lap,twice_eq (scaled_smooth j), ← scaled_lap,basis]

lemma shiftD {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (v z : E) :
    dirD v (fun x => g (x+z)) = fun x => dirD v g (x+z) := by
  funext x
  have h := ((hg.differentiable (by simp) (x+z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).add_const z))
  unfold dirD
  rw [show fderiv ℝ (fun y => g (y+z)) x = _ from h.fderiv]
  rfl

theorem shifted_fundamental {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (z : E) :
    (∫ x, kernel (x-z) * lap g x) = g z := by
  have hd : ContDiff ℝ ∞ (fun x : E => g (x+z)) := by fun_prop
  have hs : HasCompactSupport (fun x : E => g (x+z)) := hc.comp_homeomorph (Homeomorph.addRight z)
  have h := fundamental hd hs
  have he : ∀ x, lap (fun y => g (y+z)) x = lap g (x+z) := by
    intro x
    unfold lap
    apply Finset.sum_congr rfl
    intro i _
    rw [shiftD hg,shiftD (dir_smooth hg _)]
  simp only [he,zero_add] at h
  rw [← integral_add_right_eq_self (fun x => kernel (x-z) * lap g x) (μ:=volume) z]
  simpa using h

#print axioms fundamental
#print axioms shifted_fundamental
end PolarVolumes.Schauder.Newton

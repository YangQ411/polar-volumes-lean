import Results.GCalabiControl
import Results.GCalabiCancel
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

theorem estimates_uniform_II (U : Patch) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Metric U) (a : ℝ), m.BoundsII K a →
      ∀ x : U.dom, m.Estimates C (ev x) := by
  obtain ⟨C,hC,h⟩ := energy_estimates K
  refine ⟨C+3,by positivity,?_⟩
  intro m a hm x
  obtain ⟨hg,hh,hg',hh',_,hp,hq⟩ := hm.2 x
  have hi : atM x m.G * atM x m.H = 1 := by
    rw [← at_mul,m.gh]
    exact map_one ((ev x).mapMatrix)
  obtain ⟨hs,hx,ht,hl⟩ := h _ _ (atM x (m.fixedP a)) (atF x (m.fixedQ a))
    (atF x m.Γ) hg hh hi hg' hh' hp hq
  unfold Estimates
  rw [m.lower_cancel a,map_add,map_mul,ev_cn,Complex.add_re,Complex.re_ofReal_mul,
    energy,at_pair,at_gain,at_lower]
  refine ⟨hs,?_,relax_gain _ _ _ hC hs ht,absorb_error _ _ _ a hC hs hm.1 hl⟩
  intro i j k
  exact (hx i j k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hs)

#print axioms estimates_uniform_II
end Metric
end PolarVolumes.LocalLift.Calabi

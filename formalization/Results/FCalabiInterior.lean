import Results.FCompactPositive
import Results.FCalabiCost
import Results.FLimitMaximum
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

theorem aux_eval (r : Fn U) (hr : star r = r) (k : ℝ) (y : U.dom) :
    (ev y (m.aux r k)).re =
    (ev y r).re * (ev y r).re * (ev y (energy m.G m.H m.Γ)).re + k * (ev y m.G.trace).re := by
  rw [aux,map_add,map_mul,map_mul,map_mul,ev_cn,ev_real y r hr,← Complex.ofReal_mul,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem interior_aux (r : Fn U) (hr : star r = r) (k : ℝ) (hk : 0 ≤ k)
    (y : U.dom) (K : ℝ) (hb : m.Bounds K)
    (hm : IsLocalMax (fun z => (fn (m.aux r k) z).re) (y:Z4)) :
    (ev y r).re * (ev y r).re * (ev y (lower m.G m.H m.P m.q m.Γ)).re +
    (ev y (m.cost r)).re * (ev y (energy m.G m.H m.Γ)).re +
    k * (-(2*|K|) + (ev y (traceGain m.G m.H m.Γ)).re) ≤ 0 := by
  obtain ⟨hg,hh,_,_,hp,_⟩ := hb y
  have h := max_L m y hh _ (m.real_aux r hr k) hm
  have hS := ev_real y (energy m.G m.H m.Γ) (m.star_pair _ _)
  rw [m.bochner r hr k] at h
  simp only [map_add,map_mul,ev_cn,Complex.add_re] at h
  rw [ev_real y r hr,← Complex.ofReal_mul,hS,Complex.re_ofReal_mul,
    mul_comm (ev y (m.cost r)), Complex.re_ofReal_mul, mul_comm (ev y (energy m.G m.H m.Γ)).re,Complex.re_ofReal_mul,Complex.add_re,at_frame,at_dual] at h
  exact le_trans (add_le_add
    (add_le_add_left (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (frame_pos _ _ hg hh _)) (dual_pos _ _ hg hh _)) _)
    (mul_le_mul_of_nonneg_left (add_le_add_left (abs_le.mp (trace_bound K y m.P hp)).1 _) hk)) h

end Metric
end PolarVolumes.LocalLift.Calabi

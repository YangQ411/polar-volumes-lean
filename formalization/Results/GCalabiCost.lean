import Results.FCalabiInterior
import Results.FCompactPositive
import Results.GCalabiControl
import Results.FCalabiCut
import Results.FCalabiEval
import Results.FCalabiBochner
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

theorem cost_bound_II (K : ℝ) (r : Fn U) (A : Set Z4) (hc : IsCompact A) (hs : A ⊆ U.dom) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (m : Metric U) (t : ℝ), m.BoundsII K t → ∀ y : U.dom, (y:Z4) ∈ A →
      ‖ev y (m.cost r)‖ ≤ d := by
  let g (a b : Ix) := 2 * r * D a (B b r) - 6 * D a r * B b r
  let u (z : Z4) := ∑ a : Ix, ∑ b : Ix, |K| * ‖fn (g a b) z‖
  have hu : ContinuousOn u A := by
    exact continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun b _ =>
      continuousOn_const.mul (((fn_cont (g a b)).mono hs).norm)))
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn hu
  refine ⟨|d|,abs_nonneg _,?_⟩
  intro m t hm y hy
  have hu' : u y ≤ |d| := (le_abs_self _).trans ((hd y hy).trans (le_abs_self d))
  refine le_trans ?_ hu'
  unfold Metric.cost
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro a _
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro b _
  rw [map_mul,norm_mul,← ev_fn y (g a b)]
  exact mul_le_mul_of_nonneg_right (((hm.2 y).2.2.2.1 a b).trans (le_abs_self _)) (norm_nonneg _)


namespace Metric
variable (m : Metric U)

theorem interior_aux_II (r : Fn U) (hr : star r = r) (k : ℝ) (hk : 0 ≤ k)
    (y : U.dom) (K t : ℝ) (hb : m.BoundsII K t)
    (hm : IsLocalMax (fun z => (fn (m.aux r k) z).re) (y:Z4)) :
    (ev y r).re * (ev y r).re * (ev y (lower m.G m.H m.P m.q m.Γ)).re +
    (ev y (m.cost r)).re * (ev y (energy m.G m.H m.Γ)).re +
    k * (-(2*|K|) + (ev y (traceGain m.G m.H m.Γ)).re) ≤ 0 := by
  obtain ⟨hg,hh,_,_,hp,_⟩ := hb.2 y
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


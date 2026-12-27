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

theorem cost_bound (K : ℝ) (r : Fn U) (A : Set Z4) (hc : IsCompact A) (hs : A ⊆ U.dom) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ m : Metric U, m.Bounds K → ∀ y : U.dom, (y:Z4) ∈ A →
      ‖ev y (m.cost r)‖ ≤ d := by
  let g (a b : Ix) := 2 * r * D a (B b r) - 6 * D a r * B b r
  let u (z : Z4) := ∑ a : Ix, ∑ b : Ix, |K| * ‖fn (g a b) z‖
  have hu : ContinuousOn u A := by
    exact continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun b _ =>
      continuousOn_const.mul (((fn_cont (g a b)).mono hs).norm)))
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn hu
  refine ⟨|d|,abs_nonneg _,?_⟩
  intro m hm y hy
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
  exact mul_le_mul_of_nonneg_right (((hm y).2.2.2.1 a b).trans (le_abs_self _)) (norm_nonneg _)

theorem trace_bound (K : ℝ) (y : U.dom) (M : Mat U) (h : ∀ i j, ‖ev y (M i j)‖ ≤ K) :
    |(ev y M.trace).re| ≤ 2 * |K| := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply,map_add]
  exact (norm_add_le _ _).trans (by linarith [h 0 0,h 1 1,le_abs_self K])

theorem ev_real (y : U.dom) (u : Fn U) (hu : star u = u) :
    ev y u = ((ev y u).re:ℂ) := by
  have h := congrArg Complex.im (ev_star y u)
  rw [hu,Complex.star_def,Complex.conj_im] at h
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; linarith

end PolarVolumes.LocalLift.Calabi

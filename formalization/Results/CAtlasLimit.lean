import Results.HolderJet
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace PolarVolumes.Schauder
open Set Filter Metric MeasureTheory
open scoped Topology
set_option maxHeartbeats 600000
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set E} {B : ℝ}

def BoundedLip (O : Set E) (B : ℝ) (f : E → V) :=
  (∀ x ∈ O, ‖f x‖ ≤ B) ∧ ∀ x ∈ O, ∀ y ∈ O, ‖f x - f y‖ ≤ B * dist x y

/-- Take all components along the same ultrafilter. No extraction depends on
the evaluation point, the component or the order of differentiation. -/
theorem lip_limit [ProperSpace V] (l : Ultrafilter ℕ)
    {f : ℕ → E → V} (h : ∀ n, BoundedLip O B (f n)) :
    ∃ g : E → V, BoundedLip O B g ∧ TendstoLocallyUniformlyOn f g (l : Filter ℕ) O ∧
      ∀ x ∈ O, Tendsto (fun n => f n x) (l : Filter ℕ) (𝓝 (g x)) := by
  classical
  have ex (x : E) : ∃ y : V, x ∈ O → Tendsto (fun n => f n x) (l : Filter ℕ) (𝓝 y) := by
    by_cases hx : x ∈ O
    · have hm : closedBall (0:V) B ∈ l.map (fun n => f n x) := by
        apply Ultrafilter.mem_map.mpr
        exact Filter.Eventually.of_forall (f:=(l : Filter ℕ)) (fun n =>
          mem_closedBall.mpr (by rw [dist_zero_right];exact (h n).1 x hx))
      obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:V) B).ultrafilter_le_nhds' _ hm
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun e => False.elim (hx e)⟩
  choose g hg using ex
  have hb : BoundedLip O B g := by
    refine ⟨fun x hx => le_of_tendsto (hg x hx).norm (Eventually.of_forall fun n => (h n).1 x hx),?_⟩
    intro x hx y hy
    exact le_of_tendsto ((hg x hx).sub (hg y hy)).norm (Eventually.of_forall fun n => (h n).2 x hx y hy)
  refine ⟨g,hb,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_,hg⟩
  intro ε he x hx
  have ht : ∀ᶠ y in 𝓝 x, B * dist y x < ε/3 := by
    have hc : Continuous (fun y => B * dist y x) := by fun_prop
    exact (hc.tendsto x).eventually (gt_mem_nhds (by simp [he]))
  refine ⟨O ∩ {y | B * dist y x < ε/3},inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ht),?_⟩
  filter_upwards [(hg x hx).eventually (ball_mem_nhds _ (by positivity : 0 < ε/3))] with n hn
  intro y hy
  have h₁ : dist (g y) (g x) < ε/3 := by rw [dist_eq_norm]; exact ((hb.2 y hy.1 x hx).trans_lt hy.2)
  have h₂ : dist (f n y) (f n x) < ε/3 := by rw [dist_eq_norm]; exact ((h n).2 y hy.1 x hx).trans_lt hy.2
  have h₃ : dist (f n x) (g x) < ε/3 := hn
  linarith [dist_triangle (g y) (g x) (f n x),dist_triangle (g y) (f n x) (f n y),
    dist_comm (f n x) (g x),dist_comm (f n x) (f n y)]

#print axioms lip_limit
end PolarVolumes.Schauder
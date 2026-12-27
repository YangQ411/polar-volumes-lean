import Results.CAtlasClassical
import Results.EBanachNormalizeJet
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

variable {V : Type} [NormedAddCommGroup V]
    [ProperSpace V] {O : Set Z4} {B α : ℝ}

lemma control_limit (l : Ultrafilter ℕ) {f : ℕ → Z4 → V} (ha : 0 < α)
    (h : ∀ n, Control O α B (f n)) :
    ∃ g : Z4 → V, Control O α B g ∧ TendstoLocallyUniformlyOn f g (l : Filter ℕ) O ∧
      ∀ x ∈ O, Tendsto (fun n => f n x) (l : Filter ℕ) (𝓝 (g x)) := by
  classical
  have ex (x : Z4) : ∃ y : V, x ∈ O → Tendsto (fun n => f n x) (l : Filter ℕ) (𝓝 y) := by
    by_cases hx : x ∈ O
    · have hm : closedBall (0:V) B ∈ l.map (fun n => f n x) := by
        apply Ultrafilter.mem_map.mpr
        exact Filter.Eventually.of_forall (f:=(l : Filter ℕ)) (fun n =>
          mem_closedBall.mpr (by rw [dist_zero_right];exact (h n).1 x hx))
      obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:V) B).ultrafilter_le_nhds' _ hm
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun e => False.elim (hx e)⟩
  choose g hg using ex
  have hb : Control O α B g := by
    refine ⟨fun x hx => le_of_tendsto (hg x hx).norm (Eventually.of_forall fun n => (h n).1 x hx),?_⟩
    intro x hx y hy
    exact le_of_tendsto ((hg x hx).sub (hg y hy)).norm (Eventually.of_forall fun n => (h n).2 x hx y hy)
  refine ⟨g,hb,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_,hg⟩
  intro ε he x hx
  have ht : ∀ᶠ y in 𝓝 x, B * dist y x ^ α < ε/3 := by
    have hc : Continuous (fun y => B * dist y x ^ α) :=
      continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr ha.le))
    exact (hc.tendsto x).eventually (gt_mem_nhds (by simp [he, Real.zero_rpow ha.ne']))
  refine ⟨O ∩ {y | B * dist y x ^ α < ε/3},inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ht),?_⟩
  filter_upwards [(hg x hx).eventually (ball_mem_nhds _ (by positivity : 0 < ε/3))] with n hn
  intro y hy
  have h₁ : dist (g y) (g x) < ε/3 := by rw [dist_eq_norm]; exact ((hb.2 y hy.1 x hx).trans_lt hy.2)
  have h₂ : dist (f n y) (f n x) < ε/3 := by rw [dist_eq_norm]; exact ((h n).2 y hy.1 x hx).trans_lt hy.2
  have h₃ : dist (f n x) (g x) < ε/3 := hn
  linarith [dist_triangle (g y) (g x) (f n x),dist_triangle (g y) (f n x) (f n y),
    dist_comm (f n x) (g x),dist_comm (f n x) (f n y)]

omit [ProperSpace V] in
lemma control_cont {f : Z4 → V} (ha : 0 < α) (h : Control O α B f) :
    ContinuousOn f O := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  have hc : Continuous (fun y : Z4 => B * dist y x ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr ha.le))
  have hm : ∀ᶠ y in 𝓝 x, B * dist y x ^ α < ε :=
    (hc.tendsto x).eventually (gt_mem_nhds (by simp [he, Real.zero_rpow ha.ne']))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨δ,hδ,fun y hy hxy => ?_⟩
  rw [dist_eq_norm]
  exact (h.2 y hy x hx).trans_lt (hd hxy)

#print axioms control_limit
end PolarVolumes.LocalLift.PathCompact

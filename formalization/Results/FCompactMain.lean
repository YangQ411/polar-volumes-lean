import Results.FCompactJet
import Results.FCompactSchauder
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000


variable {f : ℕ → Z4 → ℝ} {U : Set Z4} {α : ℝ}

theorem uniform_ball {x : Z4} (ha : 0 < α) (hl : α < 1)
    (h : ∃ W ∈ 𝓝 x, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∀ z ∈ W, ContDiffAt ℝ ∞ (f n) z ∧ ‖f n z‖ ≤ B) ∧
      BoundedLip W B (fullTrace (f n))) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ n, Jet (ball x δ) α M (f n) := by
  obtain ⟨W,hW,B,hB,hf⟩ := h
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp hW
  let V := ball x (r/2)
  have ho : IsOpen V := isOpen_ball
  have hv : closure V ⊆ ball x r :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))
  have hk : IsCompact (closure V) := (isCompact_closedBall x r).of_isClosed_subset
    isClosed_closure (hv.trans ball_subset_closedBall)
  obtain ⟨D,hD,hx,_,M,hM,hj⟩ :=
    uniform_jet ho hk (mem_ball_self (half_pos hr)) hB ha hl
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  have hsub : V ⊆ W := subset_closure.trans (hv.trans hi)
  refine ⟨δ,M,hδ,hM,fun n => ?_⟩
  have hsm (z) (hz : z ∈ closure V) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (f n) y := by
    filter_upwards [isOpen_ball.mem_nhds (hv hz)] with y hy using ((hf n).1 y (hi hy)).1
  have ht : BoundedLip V B (fullTrace (f n)) :=
    ⟨fun z hz => (hf n).2.1 z (hsub hz),fun z hz y hy => (hf n).2.2 z (hsub hz) y (hsub hy)⟩
  exact (hj _ hsm (fun z hz => ((hf n).1 z (hsub hz)).2) ht).local_eq hs hD (fun _ _ => rfl) le_rfl

/-- Compact passage in the fixed lifted coordinates. A single ultrafilter is
chosen before evaluating at any point or choosing a chart. -/
theorem compact_limit (l : Ultrafilter ℕ)
    (h : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∀ z ∈ W, ContDiffAt ℝ ∞ (f n) z ∧ ‖f n z‖ ≤ B) ∧
      BoundedLip W B (fullTrace (f n))) :
    let g := fun x => limUnder (l : Filter ℕ) (fun n => f n x)
    ∀ x ∈ U, ContDiffAt ℝ 2 g x ∧
      Tendsto (fun n => chartEntries (f n) x) (l : Filter ℕ) (𝓝 (chartEntries g x)) ∧
      ∃ W ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ Jet W (1/2) M g := by
  intro g x hx
  have ha : 0 < (1/2:ℝ) := by norm_num
  obtain ⟨δ,M,hδ,hM,hj⟩ := uniform_ball ha (by norm_num) (h x hx)
  obtain ⟨u,hu,hc,ht⟩ := jet_limit l ha isOpen_ball (convex_ball x δ) hj
  have he : EqOn g u (ball x δ) := by
    intro y hy
    have h₀ : Tendsto (fun n => f n y) (l : Filter ℕ) (𝓝 (u y)) :=
      (continuous_fst.tendsto (chartEntries u y)).comp (ht y hy)
    exact h₀.limUnder_eq
  have hU := mem_ball_self (x:=x) hδ
  have hgu : g =ᶠ[𝓝 x] u := he.eventuallyEq_of_mem (ball_mem_nhds _ hδ)
  refine ⟨(hc.contDiffAt (ball_mem_nhds _ hδ)).congr_of_eventuallyEq hgu,?_,
    ball x δ,ball_mem_nhds _ hδ,M,hM,hu.local_eq Subset.rfl isOpen_ball he le_rfl⟩
  have heq : chartEntries g x = chartEntries u x := by
    unfold chartEntries
    rw [hgu.eq_of_nhds,(hgu.fderiv (𝕜:=ℝ)).fderiv_eq,hgu.fderiv_eq (𝕜:=ℝ)]
  rw [heq]
  exact ht x hU

#print axioms compact_limit
end PolarVolumes.LocalLift.PathCompact

import Results.PerturbLinearity
import Results.PerturbJet
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set Filter MeasureTheory Lifted Metric
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {α : ℝ}

lemma coeff_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] ℝ) (u v : V) : A (u-v) = A u - A v := map_sub A u v

theorem entries_sub (hα : 0 < α) (hl : α < 1) (u v : Source α) (x : E) :
    entries (solve (u-v)) x = entries (solve u) x - entries (solve v) x := by
  obtain ⟨ha,hb⟩ := solve_differences hα hl u v
  unfold entries
  rw [hb,ha,solve_sub hα]
  rfl

theorem response (hα : 0 < α) (hl : α < 1) {A : Coeff} {C ε : ℝ}
    (he : 0 ≤ ε) (ha : Small (V:=FullJet) A α ε) (hc : 0 < C)
    (hjet : ∀ u : Source α, Jet univ α (‖u‖*C) (solve u)) (u : Source α) :
    ∃ v : Source α, ‖v‖ ≤ 3*ε*(‖u‖*C) ∧ data v = fun x => A x (entries (solve u) x) := by
  have hm := mul_nonneg (norm_nonneg u) hc.le
  obtain ⟨b,c⟩ := entries_bound hα hl hm (hjet u)
  exact bound_pack (by positivity) (small_apply (V:=FullJet) hm b c he ha)

theorem particular (hα : 0 < α) (hl : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (A : Coeff) (f : E → ℝ) {M : ℝ},
      Small (V:=FullJet) A α ε → 0 ≤ M → Bound univ α M f → tsupport f ⊆ closedBall 0 (1/4) →
      ∃ u : E → ℝ, Jet univ α (M*C) u ∧ ∀ x ∈ ball (0:E) (1/4),
        lap u x + A x (entries u x) = f x := by
  obtain ⟨C,hC,H⟩ := localized_jet hα hl
  let ε := (6*C)⁻¹
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,2*C,he,by positivity,?_⟩
  intro A f M ha hm hf hs
  have hj (u : Source α) : Jet univ α (‖u‖*C) (solve u) :=
    H (norm_nonneg _) (data_cont hα u) (data_bound u)
  choose q hq eq using response hα hl he.le ha hC hj
  have h0 : q 0 = 0 := norm_le_zero_iff.mp (by simpa using hq 0)
  have sub (u v : Source α) : q (u-v) = q u - q v := by
    apply field_ext
    intro x
    change data (q (u-v)) x.x = data (q u) x.x - data (q v) x.x
    simp only [eq,entries_sub hα hl]
    exact coeff_sub (V:=FullJet) (A x.x) (entries (solve u) x.x) (entries (solve v) x.x)
  have half (u v : Source α) : ‖q u-q v‖ ≤ 1/2 * ‖u-v‖ := by
    rw [← sub]
    exact (hq _).trans_eq (by unfold ε; field_simp; ring)
  obtain ⟨b,hb,eb⟩ := bound_pack hm hf
  obtain ⟨u,hu,hbu⟩ := source_fixed q h0 half b
  have e (x : E) : data u x = f x - A x (entries (solve u) x) := by
    have k := congrArg (fun v : Source α => data v x) hu
    change data u x = data b x - data (q u) x at k
    rw [eb,eq] at k
    exact k
  have supp : tsupport (data u) ⊆ closedBall 0 (1/4) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hn' : x ∉ tsupport f := fun h => hn (hs h)
    rw [mem_closedBall,dist_zero_right,not_le] at hn
    exact hx (by rw [e,image_eq_zero_of_notMem_tsupport hn',ha.2.2 x hn]; simp)
  obtain ⟨_,_,pp⟩ := poisson hα hl
  have eqp := (pp (norm_nonneg u) (data_cont hα u) (data_bound u) supp).2
  refine ⟨solve u,?_,?_⟩
  · have ht : ‖u‖*C ≤ M*(2*C) := by
      nlinarith [mul_le_mul_of_nonneg_right (show ‖u‖ ≤ 2*M by linarith) hC.le]
    constructor
    · intro x hx
      obtain ⟨i,j,k,l,m⟩ := (hj u).1 x hx
      exact ⟨i,j,k.trans ht,l.trans ht,m.trans ht⟩
    exact fun x hx y hy => ((hj u).2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))
  intro x hx
  have ep : lap (solve u) x = data u x := eqp hx
  rw [ep,e]
  ring

#print axioms particular
end PolarVolumes.Schauder.Newton

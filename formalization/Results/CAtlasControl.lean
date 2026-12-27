import Results.HolderJet
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace PolarVolumes.Schauder
open Set Metric
set_option maxHeartbeats 550000
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} {α M δ : ℝ}

/-- Enlarge the seminorm constant only for pairs outside a common local ball. -/
def gapFactor (α δ : ℝ) := 1 + 2 / δ ^ α

lemma gap_ge (hδ : 0 < δ) (α : ℝ) : 1 ≤ gapFactor α δ := by
  unfold gapFactor
  exact le_add_of_nonneg_right (by positivity)

def Control (U : Set E) (α M : ℝ) (f : E → V) : Prop :=
  (∀ x ∈ U, ‖f x‖ ≤ M) ∧ ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ M * dist x y ^ α

lemma pair_bound (ha : 0 < α) (hm : 0 ≤ M) (hδ : 0 < δ) (f : E → V)
    (h0 : ∀ x ∈ U, ‖f x‖ ≤ M)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist x y < δ → ‖f x - f y‖ ≤ M * dist x y ^ α) :
    Control U α (gapFactor α δ * M) f := by
  have hle := le_mul_of_one_le_left hm (gap_ge hδ α)
  refine ⟨fun x hx => (h0 x hx).trans hle,?_⟩
  intro x hx y hy
  rcases lt_or_ge (dist x y) δ with hd|hd
  · exact (h x hx y hy hd).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have ht := Real.rpow_le_rpow hδ.le hd ha.le
  have hp : 0 < gapFactor α δ := zero_lt_one.trans_le (gap_ge hδ α)
  refine (norm_sub_le _ _).trans ((add_le_add (h0 x hx) (h0 y hy)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le hm))
  have hn := (Real.rpow_pos_of_pos hδ α).ne'
  unfold gapFactor
  rw [add_mul,add_mul,one_mul, mul_right_comm (2 / δ ^ α),div_mul_cancel₀ _ hn,two_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem local_controls {f : E → ℝ} (h : ∀ x ∈ U, Jet (ball x δ) α M f)
    (ha : 0 < α) (hl : α < 1) (hm : 0 ≤ M) (hδ : 0 < δ) (hu : δ ≤ 1) :
    Control U α (gapFactor α δ * M) f ∧
    Control U α (gapFactor α δ * M) (fderiv ℝ f) ∧
    Control U α (gapFactor α δ * M) (fderiv ℝ (fderiv ℝ f)) := by
  have hc (x : E) (hx : x ∈ U) := (h x hx).1 x (mem_ball_self hδ)
  have hh (x y : E) (hd : dist x y < δ) : ‖x - y‖ ≤ dist x y ^ α := by
    rw [← dist_eq_norm]
    exact Real.self_le_rpow_of_le_one dist_nonneg (hd.le.trans hu) hl.le
  refine ⟨pair_bound ha hm hδ _ (fun x hx => (hc x hx).2.2.1) ?_,
    pair_bound ha hm hδ _ (fun x hx => (hc x hx).2.2.2.1) ?_,
    pair_bound ha hm hδ _ (fun x hx => (hc x hx).2.2.2.2) ?_⟩
  · intro x hx y _ hd
    exact ((convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((h x hx).1 z hz).1) (fun z hz => ((h x hx).1 z hz).2.2.2.1)
      (mem_ball.mpr (dist_comm x y ▸ hd)) (mem_ball_self hδ)).trans (mul_le_mul_of_nonneg_left (hh x y hd) hm)
  · intro x hx y _ hd
    exact ((convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((h x hx).1 z hz).2.1) (fun z hz => ((h x hx).1 z hz).2.2.2.2)
      (mem_ball.mpr (dist_comm x y ▸ hd)) (mem_ball_self hδ)).trans (mul_le_mul_of_nonneg_left (hh x y hd) hm)
  · intro x hx y _ hd
    exact (h x hx).2 x (mem_ball_self hδ) y (mem_ball.mpr (dist_comm x y ▸ hd))

#print axioms local_controls
end PolarVolumes.Schauder
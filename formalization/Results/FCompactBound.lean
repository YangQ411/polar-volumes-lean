import Results.EBanachNormalize
import Results.CAtlasLocal
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

open Schauder.Newton ChartNorm
open scoped Spatial

theorem jet_variation {v : E → ℝ} {B α : ℝ} {s : Set E} (hs : s ∈ 𝓝 (0:E))
    (h : Jet s α B v) (hb : 0 ≤ B) (hl : α < 1) :
    ∃ W ∈ 𝓝 (0:E), ∀ x ∈ W, ∀ y ∈ W, ‖entries v x - entries v y‖ ≤ B * dist x y ^ α := by
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp hs
  let δ := min r (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have ha : ball (0:E) δ ⊆ s := (ball_subset_ball (min_le_left _ _)).trans hi
  refine ⟨_,ball_mem_nhds _ hd,?_⟩
  intro x hx y hy
  have hl' : dist x y ≤ 1 := by
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    have hδ : δ ≤ 1/2 := min_le_right _ _
    linarith [dist_triangle_right x y (0:E)]
  have hh : ‖x-y‖ ≤ dist x y ^ α := by
    rw [← dist_eq_norm]; exact Real.self_le_rpow_of_le_one dist_nonneg hl' hl.le
  have h₀ := (convex_ball (0:E) δ).norm_image_sub_le_of_norm_fderiv_le (f:=v)
      (fun z hz => (h.1 z (ha hz)).1) (fun z hz => (h.1 z (ha hz)).2.2.2.1) hy hx
  have h₁ := (convex_ball (0:E) δ).norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ v)
      (fun z hz => (h.1 z (ha hz)).2.1) (fun z hz => (h.1 z (ha hz)).2.2.2.2) hy hx
  have he := mul_le_mul_of_nonneg_left hh hb
  exact max_le (h₀.trans he) (max_le (h₁.trans he) (h.2 x (ha hx) y (ha hy)))

theorem shifted_bound {g : Z4 → ℝ} {x : Z4} {B α : ℝ} {s : Set Z4}
    (hs : s ∈ 𝓝 x) (h : Jet s α B g) (hb : 0 ≤ B)
    (ha : 0 < α) (hl : α < 1) (L : E →L[ℝ] Z4) :
    let v := g ∘ shift x L
    ∃ a M : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ M ∧ ∃ W ∈ 𝓝 (0:E),
      ∀ y ∈ W, ∀ z ∈ W, ‖entries v y - entries v z‖ ≤ M * dist y z ^ a := by
  intro v
  have hs' : Jet (interior s) α B g :=
    ⟨fun z hz => h.1 _ (interior_subset hz), fun z hz w hw => h.2 z (interior_subset hz) w (interior_subset hw)⟩
  have he (u : E) : HasFDerivAt (shift x L) L u := L.hasFDerivAt.const_add x
  have hm : (shift x L) ⁻¹' (interior s) ∈ 𝓝 (0:E) :=
    (he 0).continuousAt.preimage_mem_nhds (by rw [shift_zero]; exact interior_mem_nhds.mpr hs)
  have hM : 0 ≤ B * affineFactor α ‖L‖ := by unfold affineFactor; positivity
  exact ⟨α,_,ha,hl,hM,jet_variation hm (hs'.affine isOpen_interior he ha hb) hM hl⟩

#print axioms shifted_bound
end PolarVolumes.LocalLift.PathCompact

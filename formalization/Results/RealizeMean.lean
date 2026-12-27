import Results.RealizeGraph
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 800000
open Linearization Linearization.Model
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {C : Lifted.Cover I Z4 Plane} {α : ℝ}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {W : Plane → Differential →L[ℝ] B} {hw : Continuous W}

theorem Genuine.jet_faithful (H : Genuine v z C) (T : Target (body v z)) (ha : 0 < α)
    {u w : C.TwoSpace α} (he : jetValue u =ᵐ[volume.restrict (body v z)] jetValue w) :
    u = w := by
  have hk : body v z ⊆ closure (interior (body v z)) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.inside⟩]
    exact subset_closure
  have h := Measure.eqOn_of_ae_eq he (H.descent ha (C.inclusion α u))
    (H.descent ha (C.inclusion α w)) hk
  apply C.jet_unique
  apply Subtype.ext
  apply field_ext
  intro x
  have hx : C.point x ∈ body v z := by rw [← H.2]; exact mem_range_self x
  have e := h hx
  unfold jetValue at e
  rw [descend_site,descend_site] at e
  exact e

include hv in
theorem Genuine.energy_with_mean (H : Genuine v z C) (T : Target (body v z))
    (U : Primal (body v z) φ p) (V : Primal (body v z) φ₀ p₀)
    (m : space T.compact W hw →L[ℝ] ℝ)
    (hm : ∀ a : tests, m (test (Model.A T.compact) (derivL W T.compact hw) a) =
      ∫ x, a.val (p x) ∂jacMeasure p₀)
    (u : C.TwoSpace α) (ha : 0 < α) :
    ∃ x : space T.compact W hw,
      ⇑(J T.compact W hw x) =ᵐ[volume.restrict (body v z)] jetValue u ∧
      ⇑x.val.snd =ᵐ[volume.restrict (body v z)] (fun q => W q (interiorD (body v z) (jetValue u) q)) ∧
      m x = ∫ y, jetValue u (p y) ∂jacMeasure p₀ := by
  obtain ⟨x,he,hx,g,hg,hb⟩ := H.energy_graph W hw hv T u ha
  refine ⟨x,he,hx,?_⟩
  have ht := (m.continuous.tendsto x).comp hg
  simp only [Function.comp_def,hm] at ht
  have : IsFiniteMeasure (jacMeasure p₀) := ⟨by rw [V.total T]; exact T.compact.measure_lt_top⟩
  have hr (y : Plane) : p y ∈ body v z :=
    interior_subset (by rw [← U.image T]; exact mem_range_self y)
  refine tendsto_nhds_unique ht (tendsto_integral_of_dominated_convergence
    (fun _ => 1 + ‖C.inclusion α u‖)
    (fun n => ((tests_smooth (g n)).continuous.comp U.jac.continuous).aestronglyMeasurable)
    (integrable_const _) ?_ ?_)
  · intro n
    filter_upwards with y
    have hle : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    have h := dist_triangle ((g n).val (p y)) (jetValue u (p y)) 0
    rw [dist_zero_right,dist_zero_right] at h
    exact h.trans (add_le_add ((hb n (p y) (hr y)).trans hle)
      (descend_bound (C.inclusion α u) (p y)))
  · filter_upwards with y
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hb n (p y) (hr y))
      tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms Genuine.jet_faithful
#print axioms Genuine.energy_with_mean
end PolarVolumes.LocalLift
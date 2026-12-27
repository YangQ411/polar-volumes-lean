import Results.CAtlasFinite
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 300000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Genuine.smooth_field [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (f : I → Z4 → V) (hf : ∀ i x, x ∈ closure (A.U i) → ContDiffAt ℝ 1 (f i) x) :
    ∃ a : Field (A.weight α) V, ∀ x : A.Site, a.val.1 x = f x.i x.x := by
  have h (i : I) : ∃ M : ℝ, Schauder.Control (A.U i) α M (f i) := by
    have hloc : LocallyLipschitzOn (closure (A.U i)) (f i) := by
      intro x hx
      obtain ⟨K,t,ht,hlip⟩ := (hf i x hx).exists_lipschitzOnWith
      exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hlip⟩
    obtain ⟨K,hK⟩ := hloc.exists_lipschitzOnWith_of_compact (H.compact_chart i)
    obtain ⟨B,hB⟩ := (H.compact_chart i).exists_bound_of_continuousOn hK.continuousOn
    have hm : 0 ≤ max B (K:ℝ) := le_max_of_le_right K.coe_nonneg
    refine ⟨_,Schauder.pair_bound ha hm zero_lt_one _ (fun x hx =>
      (hB _ (subset_closure hx)).trans (le_max_left _ _)) ?_⟩
    intro x hx y hy he
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul x (subset_closure hx) y (subset_closure hy)).trans
      (mul_le_mul (le_max_right _ _) (Real.self_le_rpow_of_le_one dist_nonneg he.le hl.le)
        dist_nonneg hm)
  choose M hM using h
  obtain ⟨B,hB⟩ := (finite_range M).bddAbove
  have hb (i) : M i ≤ max 0 B := (hB (mem_range_self i)).trans (le_max_right _ _)
  obtain ⟨a,_,he⟩ := store_chart (A:=A) (α:=α) (f:=f) (le_max_left 0 B)
    ⟨fun i x hx => ((hM i).1 x hx).trans (hb i),
      fun i x hx y hy => ((hM i).2 x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hb i) (by positivity))⟩
  exact ⟨a,he⟩

#print axioms Genuine.smooth_field
end PolarVolumes.LocalLift

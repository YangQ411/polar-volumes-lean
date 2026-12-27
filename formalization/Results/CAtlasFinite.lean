import Results.CAtlasCompact
import Results.CAtlasJoin
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization
open Schauder (Jet gapFactor gap_ge compact_estimate)
open PentagonToric (Vec)
open scoped Topology
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 1250000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ}

theorem Genuine.compact_chart (h : Genuine v z A) (i : I) : IsCompact (closure (A.U i)) := by
  obtain ⟨s,_,a,e,_⟩ := h.1 i
  rw [e]
  exact a.compact

/-- All choices of domains, constants and Lebesgue numbers precede the solution.
The local lift runs on an open extension of each chart. -/
theorem Genuine.finite_upgrade [Finite I] (h : Genuine v z A)
    (ha : 0 < α) (hl : α < 1)
    {P : Type} (mass : P → Model.L (body v z) ℝ) (R : P → ℝ) (hr : ∀ p, 0 ≤ R p)
    (hlocal : ∀ i x, x ∈ closure (A.U i) →
      ∃ W : Set Z4, IsOpen W ∧ x ∈ W ∧ ∃ C : ℝ, ∀ p,
        ∃ f : Z4 → ℝ, Jet W α (C * R p) f ∧ f =ᵐ[volume.restrict W] ⇑(mass p) ∘ A.proj i) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, ∃ k : A.TwoSpace α,
      (jetValue k =ᵐ[volume.restrict (body v z)] ⇑(mass p)) ∧
      ‖k‖ ≤ C * R p ∧ ∀ i, ContDiffOn ℝ 2 (jetValue k ∘ A.proj i) (A.U i) := by
  classical
  choose δ B hd hb hu using fun i => compact_estimate (h.compact_chart i)
    (fun p => ⇑(mass p) ∘ A.proj i) R hr α (hlocal i)
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < δ i :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd i))
  obtain ⟨t,⟨ht,ht'⟩,ht₀⟩ := ((e.and (eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).and self_mem_nhdsWithin).exists
  have htp : 0 < t := ht₀
  obtain ⟨C,hC⟩ := (finite_range B).bddAbove
  have hCp : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨gapFactor α t * max 1 C, mul_pos (zero_lt_one.trans_le (gap_ge htp α)) hCp,?_⟩
  intro p
  choose f hf he using fun i => hu i p
  have hj (i) (x) (hx : x ∈ A.U i) : Jet (Metric.ball x t) α (max 1 C * R p) (f i) :=
    (hf i x (subset_closure hx)).local_eq (Metric.ball_subset_ball (ht i).le) Metric.isOpen_ball
      (fun _ _ => rfl) (mul_le_mul_of_nonneg_right ((hC (mem_range_self i)).trans
        (le_max_right _ _)) (hr p))
  rw [mul_assoc]
  exact h.assemble_local ha hl (mul_nonneg hCp.le (hr p)) htp ht'.le hj
    (fun i => ae_mono (Measure.restrict_mono subset_closure le_rfl) (he i))

#print axioms Genuine.finite_upgrade
end PolarVolumes.LocalLift
import Results.CAtlasControl
import Results.CAtlasPack
import Results.CAtlasAgree
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization
open Schauder (Jet Control gapFactor gap_ge local_controls)
open PentagonToric (Vec)
open scoped Topology
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 1200000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover I Z4 Plane} {α M : ℝ} {m : Model.L (body v z) ℝ} {f : I → Z4 → ℝ}

lemma on_chart_of_control {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : I → Z4 → V} (p : ∀ i, Control (A.U i) α M (g i)) : OnCharts A α M g :=
  ⟨fun i => (p i).1,fun i => (p i).2⟩

theorem Genuine.assemble_local [Finite I] (h : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (hm : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1)
    (hj : ∀ i x, x ∈ A.U i → Jet (Metric.ball x δ) α M (f i))
    (he : ∀ i, f i =ᵐ[volume.restrict (A.U i)] ⇑m ∘ A.proj i) :
    ∃ k : A.TwoSpace α, (jetValue k =ᵐ[volume.restrict (body v z)] ⇑m) ∧
      ‖k‖ ≤ gapFactor α δ * M ∧ ∀ i, ContDiffOn ℝ 2 (jetValue k ∘ A.proj i) (A.U i) := by
  have hd (i) (x) (hx : x ∈ A.U i) :=
    (hj i x hx).1 x (Metric.mem_ball_self hδ)
  have hc (i) : ContinuousOn (f i) (A.U i) :=
    fun x hx => (hd i x hx).1.continuousAt.continuousWithinAt
  have b (i) := local_controls (hj i) ha hl hm hδ hu
  have h₀ : OnCharts A α (gapFactor α δ * M) f := on_chart_of_control fun i => (b i).1
  have h₁ : OnCharts A α (gapFactor α δ * M) (fun i => fderiv ℝ (f i)) :=
    on_chart_of_control (V:=Grad Z4) fun i => (b i).2.1
  have h₂ : OnCharts A α (gapFactor α δ * M) (fun i => fderiv ℝ (fderiv ℝ (f i))) :=
    on_chart_of_control (V:=Hess Z4) fun i => (b i).2.2
  obtain ⟨k,hk,eq⟩ := assemble f (mul_nonneg (zero_le_one.trans (gap_ge hδ α)) hm)
    h₀ h₁ h₂ (fun i x hx => ⟨(hd i x hx).1,(hd i x hx).2.1⟩) (h.agree hc he)
  exact ⟨k,h.match_mass k hc he eq,hk,fun i => lifted_c2 k i ha⟩
#print axioms Genuine.assemble_local
end PolarVolumes.LocalLift
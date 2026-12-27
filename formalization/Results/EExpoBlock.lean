import Results.EExpoActual
import Results.DInverseRealize
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath

theorem scalar_field [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (g : I → Z → ℝ) (hg : ∀ i x, x ∈ closure (A.U i) → ContDiffAt ℝ ∞ (g i) x) :
    ∃ T : X0 (A.weight α) id, ∀ x : A.Site, val T x = g x.i x.x := by
  obtain ⟨T,hT⟩ := H.smooth_field ha hl g (fun i x hx => (hg i x hx).of_le (by simp))
  exact ⟨⟨T,fun x y h => congrArg T.val.1 h⟩,hT⟩

theorem block_field [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (B : I → Z → OpenPath.Block ℝ) (hb : ∀ i x, x ∈ closure (A.U i) → SmoothBlock (B i) x) :
    ∃ G : OpenPath.Block (X0 (A.weight α) id), ∀ x : A.Site, atSite G x = B x.i x.x := by
  obtain ⟨a,ha'⟩ := scalar_field H ha hl (fun i x => (B i x).a) (fun i x hx => (hb i x hx).1)
  obtain ⟨d,hd⟩ := scalar_field H ha hl (fun i x => (B i x).d) (fun i x hx => (hb i x hx).2.1)
  obtain ⟨c,hc⟩ := scalar_field H ha hl (fun i x => (B i x).c) (fun i x hx => (hb i x hx).2.2.1)
  obtain ⟨e,he⟩ := scalar_field H ha hl (fun i x => (B i x).e) (fun i x hx => (hb i x hx).2.2.2)
  refine ⟨⟨a,d,c,e⟩,fun x => ?_⟩
  simp only [atSite,ha',hd,hc,he]

theorem uniform_lower [Finite I] (H : Genuine v z A)
    (f : I → Z → ℝ) (hc : ∀ i, ContinuousOn (f i) (closure (A.U i)))
    (hp : ∀ i x, x ∈ closure (A.U i) → 0 < f i x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i x, x ∈ closure (A.U i) → δ ≤ f i x := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨C,hC⟩ := (H.compact_chart i).exists_bound_of_continuousOn
    ((hc i).inv₀ (fun x hx => (hp i x hx).ne'))
  have he : 0 < (|C| + 1)⁻¹ := by positivity
  filter_upwards [(eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with δ hδ
  intro x hx
  apply hδ.le.trans
  rw [inv_le_comm₀ (by positivity) (hp i x hx)]
  exact (le_of_lt (lt_add_of_le_of_pos
    (((le_abs_self (f i x)⁻¹).trans (hC x hx)).trans (le_abs_self C)) zero_lt_one))

#print axioms block_field
#print axioms uniform_lower
end Expo
end PolarVolumes.LocalLift

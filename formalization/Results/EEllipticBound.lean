import Results.EBanachNormalizeJet
import Results.DGeoFields
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {I : Type} {A : Cover I Z4 Plane} {α : ℝ}

theorem chart_bound (u : A.TwoSpace α) (i : I) (x : Z4) (hx : x ∈ A.U i) :
    ‖chartEntries (jetValue u ∘ A.proj i) x‖ ≤ ‖u‖ := by
  obtain ⟨he,hf⟩ := jets_at u i x hx
  have h0 : (jetValue u ∘ A.proj i) x = u.val.1.val.val.1 ⟨i,x,hx⟩ :=
    descend_site (A.inclusion α u) ⟨i,x,hx⟩
  unfold chartEntries
  rw [he,hf,h0,Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (point_bound u.val.1.val ⟨i,x,hx⟩).trans (norm_fst_le u.val)
  · exact (point_bound u.val.2.1 ⟨i,x,hx⟩).trans
      ((norm_fst_le u.val.2).trans (norm_snd_le u.val))
  · exact (point_bound u.val.2.2 ⟨i,x,hx⟩).trans
      ((norm_snd_le u.val.2).trans (norm_snd_le u.val))

#print axioms chart_bound
end PolarVolumes.LocalLift

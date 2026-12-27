import Results.DGeoCoeff
import Results.DBoundField
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 17000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

namespace RadialJet
attribute [local instance high] gradGroup gradSpace hessGroup hessSpace topGroup topSpace

theorem fields [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (C : I → Z → Matrix Idx Idx ℝ)
    (hc : ∀ i, SmoothCoeff (closure (A.U i)) (C i)) :
    ∃ (a : OpenPath.DualField (A.weight α) (Grad Z))
      (b : OpenPath.DualField (A.weight α) (Hess Z)),
      (∀ x : A.Site, a.val.1 x = drift axis (C x.i) x.x) ∧
      (∀ x : A.Site, b.val.1 x = principal axis (C x.i) x.x) := by
  obtain ⟨a,h₁⟩ := H.smooth_field ha hl (fun i => drift axis (C i))
    (fun i _ hx => (drift_smooth axis (hc i) hx).of_le (by simp))
  obtain ⟨b,h₂⟩ := H.smooth_field ha hl (fun i => principal axis (C i))
    (fun i _ hx => (principal_smooth axis (hc i) hx).of_le (by simp))
  exact ⟨a,b,h₁,h₂⟩

lemma jets_at (u : A.TwoSpace α) (i : I) (x : Z) (hx : x ∈ A.U i) :
    fderiv ℝ (jetValue u ∘ A.proj i) x = u.val.2.1.val.1 ⟨i,x,hx⟩ ∧
    fderiv ℝ (fderiv ℝ (jetValue u ∘ A.proj i)) x = u.val.2.2.val.1 ⟨i,x,hx⟩ := by
  have e (x : Z) (hx : x ∈ A.U i) : fderiv ℝ (jetValue u ∘ A.proj i) x =
      u.val.2.1.val.1 (A.coord i x) := by
    apply HasFDerivAt.fderiv
    refine (u.property i x hx).1.congr_of_eventuallyEq ?_
    filter_upwards [(A.op i).mem_nhds hx] with z hz
    rw [A.coord_in _ _ hz]
    exact descend_site (A.inclusion α u) ⟨i,z,hz⟩
  have hh := (u.property i x hx).2.congr_of_eventuallyEq
    (show fderiv ℝ (jetValue u ∘ A.proj i) =ᶠ[𝓝 x] (fun y => u.val.2.1.val.1 (A.coord i y)) from
      ((A.op i).eventually_mem hx).mono (fun z hz => e z hz))
  rw [← A.coord_in _ _ hx]
  exact ⟨e x hx,hh.fderiv⟩

theorem evaluate (ha : 0 < α) (C : I → Z → Matrix Idx Idx ℝ)
    (hc : ∀ i, SmoothCoeff (closure (A.U i)) (C i))
    {a : OpenPath.DualField (A.weight α) (Grad Z)}
    {b : OpenPath.DualField (A.weight α) (Hess Z)}
    (h₁ : ∀ x : A.Site, a.val.1 x = drift axis (C x.i) x.x)
    (h₂ : ∀ x : A.Site, b.val.1 x = principal axis (C x.i) x.x)
    (u : A.TwoSpace α) (x : A.Site) :
    a.val.1 x (u.val.2.1.val.1 x) + b.val.1 x (u.val.2.2.val.1 x) =
      divergence (C x.i) (jetValue u ∘ A.proj x.i) x.x := by
  obtain ⟨i,x,hx⟩ := x
  obtain ⟨he,hf⟩ := jets_at u i x hx
  rw [h₁,h₂,← he,← hf]
  exact contraction axis (hc i) (subset_closure hx)
    ((lifted_c2 u i ha).contDiffAt ((A.op i).mem_nhds hx))

#print axioms evaluate
#print axioms fields
end RadialJet
end PolarVolumes.LocalLift

import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set
open scoped ContDiff Topology Manifold
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 12000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth local representatives of a function on a closed set glue to a
single global representative, by imposing singleton fibers on the set. -/
theorem patch {K : Set E} (hK : IsClosed K) {f : E → F}
    (h : ∀ x ∈ K, ∃ g : E → F, ContDiffAt ℝ ∞ g x ∧ g =ᶠ[𝓝[K] x] f ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  let t : E → Set F := fun x => {y | x ∈ K → y = f x}
  have ht (x) : Convex ℝ (t x) := (convex_singleton (f x)).setOfPred_const_imp
  suffices ∃ g : C^∞⟮𝓘(ℝ,E), E; 𝓘(ℝ,F), F⟯, ∀ x, g x ∈ t x by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx => hg x hx⟩
  apply exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) ht
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨g,_,he,hs⟩ := h x hx
    have hh : ∀ᶠ y in 𝓝 x, g y ∈ t y := eventually_nhdsWithin_iff.mp he
    refine ⟨_,hs.and hh,g,contMDiffOn_iff_contDiffOn.mpr ?_,fun _ hy => hy.2⟩
    exact fun _ hy => hy.1.contDiffWithinAt
  · exact ⟨Kᶜ,hK.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,
      fun _ hy he => False.elim (hy he)⟩

#print axioms patch
end PolarVolumes.LocalLift.Seeley

import Results.ERebuildSplit
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Rebuild
variable {K : Set Plane}

/-- The derivative of the ambient correction need only be continuous along K. -/
theorem transfer (T : Target K) (h : Plane → ℝ) (k G : Plane → Plane)
    (w : Plane → ℝ) (g : Plane → Plane)
    (dh : ∀ y ∈ K, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ K, ContinuousAt k y)
    (hg : MapsTo G K K) (dg : ∀ y ∈ K, ContDiffAt ℝ ∞ G y)
    (dw : ∀ y ∈ K, ContDiffAt ℝ ∞ w y)
    (dg' : ∀ y ∈ K, ContinuousAt g y)
    (de : ∀ y ∈ interior K, HasFDerivAt (fun q => h (G q) + w q) (cot (g y)) y) :
    ∀ y ∈ K, HasFDerivAt (fun q => h (G q) + w q) (cot (g y)) y := by
  let D := fun y => (cot (k (G y))).comp (fderiv ℝ G y) + fderiv ℝ w y
  have hd (y) (hy : y ∈ K) : HasFDerivAt (fun q => h (G q) + w q) (D y) y :=
    ((dh _ (hg hy)).comp y ((dg y hy).differentiableAt (by simp)).hasFDerivAt).add
      ((dw y hy).differentiableAt (by simp)).hasFDerivAt
  have hD : ContinuousOn D K := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    exact ((cotL.continuous.continuousAt.comp ((dk _ (hg hy)).comp (dg y hy).continuousAt)).clm_comp
      ((dg y hy).fderiv_right (m:=0) (by simp)).continuousAt).add
      ((dw y hy).fderiv_right (m:=0) (by simp)).continuousAt
  have hi : EqOn D (cotL ∘ g) (interior K) := fun y hy =>
    (hd y (interior_subset hy)).unique (de y hy)
  have he := hi.of_subset_closure hD
    (fun y hy => (cotL.continuous.continuousAt.comp (dg' y hy)).continuousWithinAt)
    interior_subset (by
      rw [T.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.inside⟩]
      exact subset_closure)
  intro y hy
  have heq : D y = cot (g y) := he hy
  rw [← heq]
  exact hd y hy

#print axioms transfer
end Rebuild
end PolarVolumes.LocalLift

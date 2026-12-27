import Fwd.FanBridge

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Reduction Diagram
open scoped ContDiff Manifold
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 750000
variable {m : ℕ} {s : Param m ℤ}

/-- The finite cyclic cover, actual analytic atlas, strata, smooth reduction
and equivariant identification of the integral torus action. -/
theorem atlas (hs : Strict (point s)) :
    letI := linkChart hs
    letI := coneChart hs
    letI := Analytic.Patch.analyticSpace (covered hs)
    AddMonoid.FG (Toric.lattice (ray s)) ∧
    (∀ x : Moment.target (ray s), ∃ i, x ∈ (patch hs i).source) ∧
    IsManifold 𝓘(ℂ,Analytic.W) ω (Moment.target (ray s)) ∧
    (∀ i j z, z ∈ (patch hs i).overlap (patch hs j) →
      AnalyticAt ℂ ((patch hs i).transition (patch hs j)) z) ∧
    Set.range (Analytic.face (v:=ray s)) = Analytic.Patch.labels (σ m) ∧
    (∀ x y : Moment.target (ray s), Analytic.sameOrbit x y ↔ Analytic.face x = Analytic.face y) ∧
    SmoothCone (ray s) ∧
    Moment.EquivariantBridge (sectionT s) ∧
    (∃ E : Diffeomorph 𝓘(ℝ,Analytic.M) 𝓘(ℝ,Analytic.W) (Punctured (ray s)) (Moment.target (ray s)) ∞,
      ∀ x : coneShell (ray s), (E (Analytic.mk x)).val = Moment.mono (ray s) x.val) := by
  let _ := linkChart hs
  let _ := coneChart hs
  let _ := Analytic.Patch.analyticSpace (covered hs)
  exact ⟨latticeFG s,
    Analytic.Patch.cover_by (σ m) (patch hs) (fun _ => rfl) (fun _ => rfl) (good hs),
    Analytic.Patch.analyticManifold (covered hs),
    fun i j => (patch hs i).analytic_transition (patch hs j),
    labels hs,Analytic.Patch.classify (covered hs),smoothCone hs,equivariant hs,smoothBridge hs⟩

#check atlas
#print axioms atlas
end Fwd

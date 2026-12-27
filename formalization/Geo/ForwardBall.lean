import Geo.ForwardEligible
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Geo.Forward
open Set Filter Topology Module
open PolarVolumes.Reduction.Patch (Coord)
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 60000
set_option maxRecDepth 3000

/-- Full coordinate targets can always be obtained by shrinking real charts. -/
theorem fullChart {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M Coord) (p : M) (hp : p ∈ e.source) :
    ∃ F : OpenPartialHomeomorph Coord Coord,
      F.source ⊆ e.target ∧ e p ∈ F.source ∧ F.target = univ ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiff ℝ ∞ F.symm ∧
      p ∈ (e.trans F).source ∧ (e.trans F).target = univ ∧
      (e.trans F).source ⊆ e.source ∧
      (∀ x ∈ F.source, (fderiv ℝ F x).IsInvertible) := by
  let V := EuclideanSpace ℝ (Fin 5)
  let A : Coord ≃L[ℝ] V := (LinearEquiv.ofFinrankEq _ _
    (show finrank ℝ Coord = finrank ℝ V by
      simp [Coord,V,finrank_prod,Complex.finrank_real_complex])).toContinuousLinearEquiv
  let x := A (e p)
  have hs : A.symm ⁻¹' e.target ∈ 𝓝 x :=
    A.symm.continuous.continuousAt (e.open_target.mem_nhds (by
      change A.symm (A (e p)) ∈ e.target
      rw [A.symm_apply_apply]
      exact e.map_source hp))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let B : OpenPartialHomeomorph V V := OpenPartialHomeomorph.univBall x r
  let F := A.toHomeomorph.transOpenPartialHomeomorph
    (B.symm.trans A.symm.toHomeomorph.toOpenPartialHomeomorph)
  have ht : B.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have hmem (z : Coord) : z ∈ F.source ↔ A z ∈ Metric.ball x r := by
    change (A z ∈ B.target ∧ B.symm (A z) ∈ (univ : Set V)) ↔ _
    simp [ht]
  have hs' : F.source ⊆ e.target := by
    intro z hz
    have t : A.symm (A z) ∈ e.target := hsub ((hmem z).mp hz)
    rwa [A.symm_apply_apply] at t
  have he : e p ∈ F.source := (hmem _).mpr (Metric.mem_ball_self hr)
  have hf : F.target = univ := by
    ext z
    change (z ∈ (univ : Set Coord) ∧ A z ∈ B.source) ↔ _
    simp [B]
  have hb : ContDiffOn ℝ ∞ F F.source :=
    A.symm.contDiff.comp_contDiffOn
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp A.contDiff.contDiffOn
        (fun z hz => (hmem z).mp hz))
  have hg : ContDiff ℝ ∞ F.symm :=
    A.symm.contDiff.comp (OpenPartialHomeomorph.contDiff_univBall.comp A.contDiff)
  refine ⟨F,hs',he,hf,hb,hg,⟨hp,he⟩,?_,inter_subset_left,?_⟩
  · apply eq_univ_of_forall
    intro z
    have hz : z ∈ F.target := hf ▸ mem_univ _
    exact ⟨hz,hs' (F.map_target hz)⟩
  intro z hz
  have hd := (hb.contDiffAt (F.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hl : Function.LeftInverse (fderiv ℝ F.symm (F z)) (fderiv ℝ F z) := by
    have inv : F.symm ∘ F =ᶠ[𝓝 z] id :=
      Eventually.mono (F.open_source.mem_nhds hz) fun _ hw => F.left_inv hw
    have eq := ((hg.differentiable (by simp) _).hasFDerivAt.comp z hd.hasFDerivAt).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq inv)
    exact fun u => congrArg (fun T : Coord →L[ℝ] Coord => T u) eq
  let L := (fderiv ℝ F z).toLinearMap
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L) rfl).mp hl.injective
  exact ⟨(LinearEquiv.ofBijective L ⟨hl.injective,sur⟩).toContinuousLinearEquiv,rfl⟩
end Geo.Forward
#print axioms Geo.Forward.fullChart


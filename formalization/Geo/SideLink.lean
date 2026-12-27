import Geo.SideCut
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ} {e : OpenPartialHomeomorph X V}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {i : Y → X} {pr : X → Y} {y : Y} {W : Finset (Z 3)}

namespace SectionSide
open Extend
theorem link (l : Level i M b) (hi : ContMDiff I 𝓘(ℝ,V) ∞ i)
    (hp : ContMDiff 𝓘(ℝ,V) I ∞ l.pr) (B : SideSplit d.H d.K)
    (hv : M (i y) (ivec (B.U (1,0))) = 0)
    (Φ : PartialDiffeomorph Extend.sideModel 𝓘(ℝ,V) (K2 × sideDisk) X ∞)
    (read : ∀ x ∈ Φ.source, along B (M (Φ x)) = x.2.1 ∧
        M (Φ x) (ivec (B.U (1,0))) = ‖x.2.2‖^2/2) :
    ∃ (u : Axis) (f : PartialDiffeomorph model I (K2 × D) Y ∞),
      f.source = u.up ⁻¹' Φ.source ∧ f.target = i ⁻¹' Φ.target ∧
      (∀ z ∈ f.source, i (f z) = Φ (u.up z) ∧
        M (i (f z)) (ivec (B.U (1,0))) = ‖z.2.2‖^2/2 ∧
        along B (M (i (f z))) = (u.raise z.2).1) ∧
      (∀ z ∈ f.source, M (i (f z)) (ivec (B.U (1,0))) ≠ 0 ↔ z.2.2 ≠ 0) ∧
      ⇑f.symm = u.down ∘ Φ.symm ∘ i := by
  obtain ⟨u,hu⟩ := axis B b _ (l.unit y) hv
  have ht (z) (hz : z ∈ Φ.source) : M (Φ z) b = u.height z.2 := by
    rw [hu,(read _ hz).1,(read _ hz).2,Axis.height,Axis.value]
  have hfor (p) (h : p ∈ u.up ⁻¹' Φ.source) : i (l.pr (Φ (u.up p))) = Φ (u.up p) :=
    l.right _ ((ht _ h).trans (u.level _))
  have back (x) (hx : x ∈ i ⁻¹' Φ.target) : u.up (u.down (Φ.symm (i x))) = Φ.symm (i x) := by
    have h := ht _ (Φ.map_target hx)
    rw [Φ.right_inv hx,l.unit] at h
    exact Prod.ext rfl (u.right h.symm)
  let f : PartialDiffeomorph model I (K2 × D) Y ∞ := {
    toFun := l.pr ∘ Φ ∘ u.up
    invFun := u.down ∘ Φ.symm ∘ i
    source := u.up ⁻¹' Φ.source
    target := i ⁻¹' Φ.target
    map_source' := fun p h => show i (l.pr (Φ (u.up p))) ∈ Φ.target by
      rw [hfor p h];exact Φ.map_source h
    map_target' := fun x h => show u.up (u.down (Φ.symm (i x))) ∈ Φ.source by
      rw [back _ h];exact Φ.map_target h
    left_inv' := by
      intro p h
      change u.down (Φ.symm (i (l.pr (Φ (u.up p))))) = p
      rw [hfor _ h,show Φ.symm (Φ (u.up p)) = u.up p from Φ.left_inv h]
      exact Prod.ext rfl (u.left _)
    right_inv' := by
      intro x h
      change l.pr (Φ (u.up (u.down (Φ.symm (i x))))) = x
      rw [back _ h,show Φ (Φ.symm (i x)) = i x from Φ.right_inv h,l.left x]
    open_source := Φ.open_source.preimage u.smoothUp.continuous
    open_target := Φ.open_target.preimage hi.continuous
    contMDiffOn_toFun := hp.comp_contMDiffOn
      (Φ.contMDiffOn.comp u.smoothUp.contMDiffOn (fun _ h => h))
    contMDiffOn_invFun := u.smoothDown.comp_contMDiffOn
      (Φ.symm.contMDiffOn.comp hi.contMDiffOn (fun _ h => h)) }
  refine ⟨u,f,rfl,rfl,?_,?_,rfl⟩
  · intro z hz
    have h : i (f z) = Φ (u.up z) := hfor _ hz
    rw [h]
    exact ⟨rfl,(read _ hz).2,(read _ hz).1⟩
  · intro z hz
    rw [show i (f z) = Φ (u.up z) from hfor _ hz,(read _ hz).2]
    simp [Axis.up,Axis.raise]
end SectionSide
end Geo
#print axioms Geo.SectionSide.link

import Attach
import Fwd.CloseProd

open P2Q P2Union P2T P2Glue Set CategoryTheory
noncomputable section
namespace Fwd.Start
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

variable {Y : Type} [TopologicalSpace Y]
    (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (e : A ≃ₜ ℂ × ℂ × Cstar) (d : B ≃ₜ ℂ × ℂ × Cstar)
    (m : ↥(A ∩ B) ≃ₜ ℂ × Cstar × Cstar)
    (p : ∀ x : ↥(A ∩ B), (e ⟨x.val,x.property.1⟩).2.2 = (m x).2.1)
    (q : ∀ x : ↥(A ∩ B), (d ⟨x.val,x.property.2⟩).2.2 = (m x).2.2)

include ha hb p q in
theorem first : SimplyConnectedSpace ↥(A ∪ B) := by
  let _ := starPath
  let f : C(↥(A ∩ B),A) := Small.incl inter_subset_left
  let g : C(↥(A ∩ B),B) := Small.incl inter_subset_right
  have P (x) : (e (f x)).2.2 = (m x).2.1 := p x
  have Q (x) : (d (g x)).2.2 = (m x).2.2 := q x
  let l : C(A,↥(A ∪ B)) := Small.incl subset_union_left
  let r : C(B,↥(A ∪ B)) := Small.incl subset_union_right
  let F : l.Homotopy (ContinuousMap.const A (r (d.symm (0,0,base)))) :=
    let s := axis e m base
    let F₁ := slide e (ContinuousMap.id A) (f.comp s)
      (by intro x; simp [s,axis,P])
    let F₂ := slide d (g.comp s) (ContinuousMap.const A (d.symm (0,0,base)))
      (by intro x; simp [s,axis,Q])
    ((ContinuousMap.Homotopy.refl l).comp F₁).trans ((ContinuousMap.Homotopy.refl r).comp F₂)
  let G : r.Homotopy (ContinuousMap.const B (l (e.symm (0,0,base)))) :=
    let s := other d m base
    let G₁ := slide d (ContinuousMap.id B) (g.comp s)
      (by intro x; simp [s,other,Q])
    let G₂ := slide e (f.comp s) (ContinuousMap.const B (e.symm (0,0,base)))
      (by intro x; simp [s,other,P])
    ((ContinuousMap.Homotopy.refl r).comp G₁).trans ((ContinuousMap.Homotopy.refl l).comp G₂)
  let S : Bool → Set ↥(A ∪ B) := fun b =>
    if b then Subtype.val ⁻¹' B else Subtype.val ⁻¹' A
  apply cover S
  · rintro (_|_)
    · exact ha.preimage continuous_subtype_val
    · exact hb.preimage continuous_subtype_val
  · intro x
    rcases x.property with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro (_|_)
    · exact inUnion (S := A) (V := A ∪ B) subset_union_left e.symm.pathConnectedSpace
    · exact inUnion (S := B) (V := A ∪ B) subset_union_right d.symm.pathConnectedSpace
  · exact inUnion (S := A ∩ B) (V := A ∪ B) (fun _ h => Or.inl h.1) m.symm.pathConnectedSpace
  · rintro (_|_) x y u v hu hv
    · exact liftThin (S := A) (V := A ∪ B) subset_union_left F u v hu hv
    · exact liftThin (S := B) (V := A ∪ B) subset_union_right G u v hu hv

#check first
#print axioms first
end Fwd.Start

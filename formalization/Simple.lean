import Glue
import Union
open Set P2Q P2T P2Glue
noncomputable section
namespace P2Union
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 200000
variable {L M T : Type} [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace T]

def slide (e : M ≃ₜ ℂ × ℂ × T) (f g : C(L,M))
    (h : ∀ x, (e (f x)).2.2 = (e (g x)).2.2) : f.Homotopy g where
  toFun p := e.symm
    ((1 - (p.1.val : ℝ)) • (e (f p.2)).1 + p.1.val • (e (g p.2)).1,
     (1 - (p.1.val : ℝ)) • (e (f p.2)).2.1 + p.1.val • (e (g p.2)).2.1,
     (e (f p.2)).2.2)
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; simp
  map_one_left := by intro x; simp [h x]

def base : Cstar := ⟨1,one_ne_zero⟩

def nullA : j.Homotopy (ContinuousMap.const A (k (bCoord.symm (0,0,base)))) :=
  let s := axis aCoord iCoord base
  let F := slide aCoord (ContinuousMap.id A) (incA.comp s)
    (by intro x; simp [s,axis,incA_proj])
  let G := slide bCoord (incB.comp s) (ContinuousMap.const A (bCoord.symm (0,0,base)))
    (by intro x; simp [s,axis,incB_proj])
  ((ContinuousMap.Homotopy.refl j).comp F).trans ((ContinuousMap.Homotopy.refl k).comp G)

def nullB : k.Homotopy (ContinuousMap.const B (j (aCoord.symm (0,0,base)))) :=
  let s := other bCoord iCoord base
  let F := slide bCoord (ContinuousMap.id B) (incB.comp s)
    (by intro x; simp [s,other,incB_proj])
  let G := slide aCoord (incA.comp s) (ContinuousMap.const B (aCoord.symm (0,0,base)))
    (by intro x; simp [s,other,incA_proj])
  ((ContinuousMap.Homotopy.refl k).comp F).trans ((ContinuousMap.Homotopy.refl j).comp G)

theorem liftThin {S V : Set L} (h : S ⊆ V) {z : V}
    (F : ContinuousMap.Homotopy
      (⟨Set.inclusion h, by fun_prop⟩ : C(S,V)) (ContinuousMap.const S z))
    {x y : V} (p q : Path x y)
    (hp : range p ⊆ (Subtype.val ⁻¹' S)) (hq : range q ⊆ (Subtype.val ⁻¹' S)) :
    p.Homotopic q := by
  have hx : x.val ∈ S := hp ⟨0,p.source⟩
  have hy : y.val ∈ S := hp ⟨1,p.target⟩
  let lift (r : Path x y) (hr : range r ⊆ (Subtype.val ⁻¹' S)) :
      Path (⟨x.val,hx⟩ : S) ⟨y.val,hy⟩ :=
    { toFun := fun t => ⟨(r t).val,hr ⟨t,rfl⟩⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg (fun v : V => v.val) r.source)
      target' := Subtype.ext (congrArg (fun v : V => v.val) r.target) }
  exact nullMaps F (lift p hp) (lift q hq)

theorem inUnion {S V : Set L} (h : S ⊆ V) (hc : PathConnectedSpace S) :
    IsPathConnected ((Subtype.val : V → L) ⁻¹' S) := by
  have e : ((Subtype.val : V → L) ⁻¹' S) = range (Set.inclusion h) := by
    ext x
    exact ⟨fun a => ⟨⟨x.val,a⟩,rfl⟩, by rintro ⟨a,rfl⟩; exact a.property⟩
  rw [e]
  exact isPathConnected_range (by fun_prop)

theorem simply : SimplyConnectedSpace U := by
  let S : Bool → Set U := fun b =>
    if b then Subtype.val ⁻¹' B else Subtype.val ⁻¹' A
  apply cover S
  · rintro (_|_)
    · exact opens.1.preimage continuous_subtype_val
    · exact opens.2.1.preimage continuous_subtype_val
  · intro x
    rcases x.property with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro (_|_)
    · exact inUnion (S := A) (V := U) subset_union_left paths.1
    · exact inUnion (S := B) (V := U) subset_union_right paths.2.1
  · exact inUnion (S := I) (V := U) (fun _ h => Or.inl h.1) paths.2.2
  · rintro (_|_) x y p q hp hq
    · exact liftThin (S := A) (V := U) subset_union_left nullA p q hp hq
    · exact liftThin (S := B) (V := U) subset_union_right nullB p q hp hq

#check slide
#print axioms slide
#check base
#print axioms base
#check nullA
#print axioms nullA
#check nullB
#print axioms nullB
#check liftThin
#print axioms liftThin
#check inUnion
#print axioms inUnion
#check simply
#print axioms simply
end P2Union

import Fwd.Small
import Excision.SmallSimplices
import Maps

open CategoryTheory AlgebraicTopology HomologicalComplex TopCat P2T
open scoped Simplicial
noncomputable section
namespace Fwd.Small
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

variable {Y : Type} [TopologicalSpace Y]
def incl {A D : Set Y} (h : A ⊆ D) : C(A,D) :=
  ⟨Set.inclusion h,by fun_prop⟩
abbrev sm {A D : Set Y} (h : A ⊆ D) := toSSet.map (ofHom (incl h))
abbrev piece (A D : Set Y) : Set D := (Subtype.val : D → Y) ⁻¹' A

theorem mono {A D : Set Y} (h : A ⊆ D) : Mono (sm h) := by
  let _ : Mono (ofHom (incl h)) := (TopCat.mono_iff_injective _).mpr
    (Set.inclusion_injective h)
  exact toSSet.map_mono _

theorem smRange {A D : Set Y} (h : A ⊆ D) :
    SSet.Subcomplex.range (sm h) = toSSet.subcomplexOfSet (X := .of D) (piece A D) := by
  ext ⟨⟨n⟩⟩ s
  rw [toSSet.mem_subcomplexOfSet_iff]
  change (∃ x, (sm h).app _ x = s) ↔ _
  constructor
  · rintro ⟨x,rfl⟩ _ ⟨z,rfl⟩
    exact (toSSetObjEquiv (TopCat.of A) _ x z).property
  · intro hs
    let φ := toSSetObjEquiv (TopCat.of D) _ s
    have hh (z : _) : (φ z).val ∈ A := hs ⟨z,rfl⟩
    refine ⟨(toSSetObjEquiv (TopCat.of A) _).symm
      ⟨fun z => ⟨(φ z).val, hh z⟩,by fun_prop⟩, ?_⟩
    apply (toSSetObjEquiv (TopCat.of D) _).injective
    ext z
    rfl

def total (n : ℕ) {V W T : Type} [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace T] (j : C(V,T)) (k : C(W,T)) : H n V × H n W →ₗ[ℚ] H n T :=
  (push n j).hom.coprod (push n k).hom

theorem openCover (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B) (n : ℕ) :
    ∃ δ : H (n+1) ↥(A ∪ B) →ₗ[ℚ] H n ↥(A ∩ B),
      LinearMap.ker δ = LinearMap.range (push (n+1) (incl (Set.subset_union_left (s := A) (t := B)))).hom ⊔
        LinearMap.range (push (n+1) (incl (Set.subset_union_right (s := A) (t := B)))).hom ∧
      LinearMap.range δ = LinearMap.ker (P2T.signed n
        (incl (Set.inter_subset_left (s := A) (t := B))) (incl (Set.inter_subset_right (s := A) (t := B)))) ∧
      ∀ t, LinearMap.range (P2T.signed t
          (incl (Set.inter_subset_left (s := A) (t := B))) (incl (Set.inter_subset_right (s := A) (t := B)))) =
        LinearMap.ker (total t
          (incl (Set.subset_union_left (s := A) (t := B))) (incl (Set.subset_union_right (s := A) (t := B)))) := by
  let T := A ∪ B
  have a : A ⊆ T := Set.subset_union_left
  have b : B ⊆ T := Set.subset_union_right
  have i : A ∩ B ⊆ A := Set.inter_subset_left
  have j : A ∩ B ⊆ B := Set.inter_subset_right
  let U : Bool → Set T := fun t => if t then piece B T else piece A T
  have small : SmallSimplicesCondition (X := .of T) U := by
    apply SmallSimplicesCondition.of_isOpen
    · rintro (_|_)
      · exact ha.preimage continuous_subtype_val
      · exact hb.preimage continuous_subtype_val
    · apply Set.eq_univ_of_forall
      intro x
      apply Set.mem_iUnion.mpr
      rcases x.property with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  let D := toSSet.subcomplexOfSets (X := .of T) U
  have sq : SSet.Subcomplex.BicartSq (SSet.Subcomplex.range (sm i ≫ sm a))
      (SSet.Subcomplex.range (sm a)) (SSet.Subcomplex.range (sm b)) D := by
    rw [smRange a,smRange b, show sm i ≫ sm a = sm (i.trans a) from rfl, smRange]
    exact { sup_eq := (toSSet.subcomplexOfSets_bool (X := .of T) U).symm
            inf_eq := (toSSet.subcomplexOfSet_inter (X := .of T) (piece A T) (piece B T)).symm }
  let _ := mono i
  let _ := mono a
  let _ := mono b
  let _ : Mono (C.map (sm i)) := inferInstanceAs (Mono (SSet.chainComplexMap (sm i) R))
  exact ssetExact (sm i) (sm j) (sm a) (sm b) D rfl sq (small.homotopyEquiv R) rfl n
#check openCover
#print axioms openCover
end Fwd.Small

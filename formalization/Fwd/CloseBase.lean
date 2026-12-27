import Fwd.SmallCover
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import QChart
import Square

open CategoryTheory P2T
noncomputable section
namespace Fwd.Close
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def zeroEquiv (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    H 0 X ≃ₗ[ℚ] ℚ :=
  (asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℚ ℚ))).toLinearEquiv

theorem zeroInj [PathConnectedSpace X] (f : C(X,Y)) :
    Function.Injective (push 0 f).hom := by
  let u := ContinuousMap.const X ()
  let v := ContinuousMap.const Unit (Classical.arbitrary X)
  have hv : u.comp v = ContinuousMap.id Unit := by ext
  have sur : Function.Surjective (push 0 u).hom := by
    intro z
    refine ⟨(push 0 v).hom z,?_⟩
    change (push 0 v ≫ push 0 u).hom z = z
    rw [← compose,hv,unitMap]
    rfl
  let _ : FiniteDimensional ℚ (H 0 X) := Module.Finite.of_surjective
    (zeroEquiv X).symm.toLinearMap (zeroEquiv X).symm.surjective
  let _ : FiniteDimensional ℚ (H 0 Unit) := Module.Finite.of_surjective
    (zeroEquiv Unit).symm.toLinearMap (zeroEquiv Unit).symm.surjective
  have e := (zeroEquiv X).finrank_eq.trans (zeroEquiv Unit).finrank_eq.symm
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr sur
  intro x y h
  apply inj
  change (push 0 ((ContinuousMap.const Y ()).comp f)).hom x =
    (push 0 ((ContinuousMap.const Y ()).comp f)).hom y
  rw [compose]
  exact congrArg (push 0 (ContinuousMap.const Y ())).hom h

theorem agree (A B : Set X) (ha : IsOpen A) (hb : IsOpen B) (n : ℕ)
    (hinj : Function.Injective (P2T.signed n
      (Small.incl (Set.inter_subset_left (s := A) (t := B)))
      (Small.incl (Set.inter_subset_right (s := A) (t := B)))))
    (u v : C(↥(A ∪ B),Y))
    (hA : push (n+1) (u.comp (Small.incl Set.subset_union_left)) =
      push (n+1) (v.comp (Small.incl Set.subset_union_left)))
    (hB : push (n+1) (u.comp (Small.incl Set.subset_union_right)) =
      push (n+1) (v.comp (Small.incl Set.subset_union_right))) :
    push (n+1) u = push (n+1) v := by
  obtain ⟨δ,hker,hran,_⟩ := Small.openCover A B ha hb n
  have d := LinearMap.range_eq_bot.mp (hran.trans (LinearMap.ker_eq_bot.mpr hinj))
  rw [d, LinearMap.ker_zero] at hker
  rw [compose,compose] at hA hB
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := (show x ∈ (⊤ : Submodule ℚ (H (n+1) ↥(A ∪ B))) from trivial)
  rw [hker] at hx
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,map_add]
  exact congrArg₂ (· + ·) (congrArg (fun t => ModuleCat.Hom.hom t a) hA)
    (congrArg (fun t => ModuleCat.Hom.hom t b) hB)

#check zeroInj
#print axioms zeroInj
#check agree
#print axioms agree
end Fwd.Close

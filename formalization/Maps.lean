import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
open CategoryTheory AlgebraicTopology
noncomputable section
namespace P2T
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 32768

abbrev HS (n : ℕ) := (singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)
abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] := (HS n).obj (TopCat.of X)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
def push (n : ℕ) (f : C(X,Y)) : H n X ⟶ H n Y := (HS n).map (TopCat.ofHom f)
theorem compose (n : ℕ) (f : C(X,Y)) (g : C(Y,Z)) :
    push n (g.comp f) = push n f ≫ push n g :=
  (HS n).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
theorem unitMap (n : ℕ) : push n (ContinuousMap.id X) = 𝟙 (H n X) :=
  (HS n).map_id (TopCat.of X)
theorem constMap {n : ℕ} (hn : n ≠ 0) (y : Y) :
    push n (ContinuousMap.const X y) = 0 := by
  have hz : CategoryTheory.Limits.IsZero (H n Unit) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℚ)
      n (ModuleCat.of ℚ ℚ) (TopCat.of Unit) hn
  change push n ((ContinuousMap.const Unit y).comp (ContinuousMap.const X ())) = 0
  rw [compose, hz.eq_of_tgt (push n (ContinuousMap.const X ())) 0]
  simp
theorem cylinderEq (n : ℕ) (e : Y ≃ₜ ℂ × ℂ × Z) (f g : C(X,Y))
    (h : ∀ x, (e (f x)).2.2 = (e (g x)).2.2) :
    push n f = push n g := by
  let F : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) :=
    { toFun := fun p => e.symm
        ((1 - (p.1.val : ℝ)) • (e (f p.2)).1 + p.1.val • (e (g p.2)).1,
         (1 - (p.1.val : ℝ)) • (e (f p.2)).2.1 + p.1.val • (e (g p.2)).2.1,
         (e (f p.2)).2.2)
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp
      map_one_left := by intro x; simp [h x] }
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    F (ModuleCat.of ℚ ℚ) n

variable {I A B T : Type} [TopologicalSpace I] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace T]
def axis (e : A ≃ₜ ℂ × ℂ × T) (u : I ≃ₜ ℂ × T × T) (t : T) : C(A,I) :=
  ⟨fun x => u.symm (0,(e x).2.2,t),by fun_prop⟩
def other (d : B ≃ₜ ℂ × ℂ × T) (u : I ≃ₜ ℂ × T × T) (t : T) : C(B,I) :=
  ⟨fun x => u.symm (0,t,(d x).2.2),by fun_prop⟩
theorem axes {n : ℕ} (hn : n ≠ 0)
    (e : A ≃ₜ ℂ × ℂ × T) (d : B ≃ₜ ℂ × ℂ × T) (u : I ≃ₜ ℂ × T × T)
    (t : T) (f : C(I,A)) (g : C(I,B))
    (hf : ∀ x, (e (f x)).2.2 = (u x).2.1)
    (hg : ∀ x, (d (g x)).2.2 = (u x).2.2) :
    (push n (axis e u t) ≫ push n f = 𝟙 (H n A)) ∧
    (push n (axis e u t) ≫ push n g = 0) ∧
    (push n (other d u t) ≫ push n f = 0) ∧
    (push n (other d u t) ≫ push n g = 𝟙 (H n B)) := by
  simp only [← compose]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← unitMap]
    apply cylinderEq n e
    intro x
    simp [hf,axis]
  · rw [← constMap (X := A) hn (d.symm (0,0,t))]
    apply cylinderEq n d
    intro x
    simp [hg,axis]
  · rw [← constMap (X := B) hn (e.symm (0,0,t))]
    apply cylinderEq n e
    intro x
    simp [hf,other]
  · rw [← unitMap]
    apply cylinderEq n d
    intro x
    simp [hg,other]

def signed (n : ℕ) (f : C(I,A)) (g : C(I,B)) :
    (H n I) →ₗ[ℚ] (H n A) × (H n B) :=
  (push n f).hom.prod (-(push n g).hom)

theorem signedOnto {n : ℕ} (hn : n ≠ 0)
    (e : A ≃ₜ ℂ × ℂ × T) (d : B ≃ₜ ℂ × ℂ × T) (u : I ≃ₜ ℂ × T × T)
    (t : T) (f : C(I,A)) (g : C(I,B))
    (hf : ∀ x, (e (f x)).2.2 = (u x).2.1)
    (hg : ∀ x, (d (g x)).2.2 = (u x).2.2) :
    Function.Surjective (signed n f g) := by
  obtain ⟨af,ag,bf,bg⟩ := axes hn e d u t f g hf hg
  rintro ⟨x,y⟩
  refine ⟨(push n (axis e u t)).hom x - (push n (other d u t)).hom y, ?_⟩
  apply Prod.ext
  · change (push n f).hom _ = x
    rw [map_sub]
    change (push n (axis e u t) ≫ push n f).hom x -
      (push n (other d u t) ≫ push n f).hom y = x
    rw [af,bf]
    simp
  · change -((push n g).hom _) = y
    rw [map_sub]
    change -((push n (axis e u t) ≫ push n g).hom x -
      (push n (other d u t) ≫ push n g).hom y) = y
    rw [ag,bg]
    simp

theorem vanish {n : ℕ} (hn : n ≠ 0)
    (e : A ≃ₜ ℂ × ℂ × T) (d : B ≃ₜ ℂ × ℂ × T) (u : I ≃ₜ ℂ × T × T)
    (t : T) (f : C(I,A)) (g : C(I,B))
    (hf : ∀ x, (e (f x)).2.2 = (u x).2.1)
    (hg : ∀ x, (d (g x)).2.2 = (u x).2.2)
    (j : C(A,X)) (k : C(B,X)) (comm : j.comp f = k.comp g) :
    push n j = 0 ∧ push n k = 0 := by
  obtain ⟨af,ag,bf,bg⟩ := axes hn e d u t f g hf hg
  have eq := congrArg (push n) comm
  rw [compose, compose] at eq
  constructor
  · have h := congrArg (fun l => push n (axis e u t) ≫ l) eq

    rw [← Category.assoc, ← Category.assoc, af, ag] at h
    simpa using h
  · have h := congrArg (fun l => push n (other d u t) ≫ l) eq

    rw [← Category.assoc, ← Category.assoc, bf, bg] at h
    simpa using h.symm

#check HS
#print axioms HS
#check H
#print axioms H
#check push
#print axioms push
#check compose
#print axioms compose
#check unitMap
#print axioms unitMap
#check constMap
#print axioms constMap
#check cylinderEq
#print axioms cylinderEq
#check axis
#print axioms axis
#check other
#print axioms other
#check axes
#print axioms axes
#check signed
#print axioms signed
#check signedOnto
#print axioms signedOnto
#check vanish
#print axioms vanish
end P2T

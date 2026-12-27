import Square
import Simple
open CategoryTheory P2T P2Q P2Union
noncomputable section
namespace P2One
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 32768

abbrev D := Cstar × Cstar
def readPair : C(I,D) := ⟨fun p => (iCoord p).2, by fun_prop⟩
def putPair : C(D,I) := ⟨fun p => iCoord.symm (0,p), by fun_prop⟩
def sendA : C(A,D) := ⟨fun p => ((aCoord p).2.2,base),by fun_prop⟩
def sendB : C(B,D) := ⟨fun p => (base,(bCoord p).2.2),by fun_prop⟩

theorem readSplit :
    push 1 readPair = push 1 incA ≫ push 1 sendA + push 1 incB ≫ push 1 sendB := by
  let _ := starPath
  have h := congrArg (fun r => push 1 readPair ≫ r) (P2Square.split base base)
  rw [Category.comp_id, Preadditive.comp_add,← compose,← compose] at h
  rw [← compose,← compose]
  exact h

theorem readRetraction :
    push 1 readPair ≫ push 1 putPair = 𝟙 (H 1 I) := by
  let F : (putPair.comp readPair).Homotopy (ContinuousMap.id I) :=
    { toFun := fun p => iCoord.symm (p.1.val • (iCoord p.2).1, (iCoord p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp [putPair,readPair]
      map_one_left := by intro x; simp }
  rw [← compose, ← unitMap]
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (putPair.comp readPair)) (g := TopCat.ofHom (ContinuousMap.id I))
    F (ModuleCat.of ℚ ℚ) 1

theorem bijective : Function.Bijective (signed 1 incA incB) := by
  refine ⟨?_,P2Union.h1⟩
  intro x y h
  have a : (push 1 incA).hom x = (push 1 incA).hom y :=
    congrArg Prod.fst h
  have b : (push 1 incB).hom x = (push 1 incB).hom y := by
    apply neg_injective
    exact congrArg Prod.snd h
  have r : (push 1 readPair).hom x = (push 1 readPair).hom y := by
    rw [readSplit]
    simp only [ModuleCat.hom_add,ModuleCat.hom_comp,LinearMap.add_apply,LinearMap.comp_apply,a,b]
  have t := congrArg (push 1 putPair).hom r
  change (push 1 readPair ≫ push 1 putPair).hom x =
    (push 1 readPair ≫ push 1 putPair).hom y at t
  rw [readRetraction] at t
  exact t

def signedIso : H 1 I ≃ₗ[ℚ] H 1 A × H 1 B :=
  LinearEquiv.ofBijective (signed 1 incA incB) bijective

/-- Only exactness at the two middle terms remains. -/
theorem h2_of_exact
    (delta : H 2 U →ₗ[ℚ] H 1 I)
    (atUnion : LinearMap.ker delta =
      LinearMap.range (push 2 j).hom ⊔ LinearMap.range (push 2 k).hom)
    (atOverlap : LinearMap.range delta = LinearMap.ker (signed 1 incA incB)) :
    FiniteDimensional ℚ (H 2 U) ∧ Module.finrank ℚ (H 2 U) = 0 := by
  have _ := (reduction delta atUnion atOverlap).mpr bijective
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩

#check D
#print axioms D
#check readPair
#print axioms readPair
#check putPair
#print axioms putPair
#check sendA
#print axioms sendA
#check sendB
#print axioms sendB
#check readSplit
#print axioms readSplit
#check readRetraction
#print axioms readRetraction
#check bijective
#print axioms bijective
#check signedIso
#print axioms signedIso
#check h2_of_exact
#print axioms h2_of_exact
end P2One

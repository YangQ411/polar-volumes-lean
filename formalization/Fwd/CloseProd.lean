import Fwd.CloseBase
import Fwd.SmallCircle

open CategoryTheory P2Q P2T
noncomputable section
namespace Fwd.Close
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y]

def prodIso (x : X) (y : Y) :
    H 1 (X × Y) ≃ₗ[ℚ] H 1 X × H 1 Y := by
  let a : C(X,X × Y) := ⟨fun u => (u,y),by fun_prop⟩
  let b : C(Y,X × Y) := ⟨fun v => (x,v),by fun_prop⟩
  let p : C(X × Y,X) := ContinuousMap.fst
  let q : C(X × Y,Y) := ContinuousMap.snd
  refine LinearEquiv.ofBijective ((push 1 p).hom.prod (push 1 q).hom) ⟨?_,?_⟩
  · intro z w h
    have h₁ : (push 1 p).hom z = (push 1 p).hom w := congrArg Prod.fst h
    have h₂ : (push 1 q).hom z = (push 1 q).hom w := congrArg Prod.snd h
    have e : 𝟙 (H 1 (X × Y)) = push 1 p ≫ push 1 a + push 1 q ≫ push 1 b := by
      rw [← compose,← compose]
      exact P2Square.split x y
    change ModuleCat.Hom.hom (𝟙 (H 1 (X × Y))) z = ModuleCat.Hom.hom (𝟙 (H 1 (X × Y))) w
    rw [e]
    simp only [ModuleCat.hom_add,ModuleCat.hom_comp,LinearMap.add_apply,LinearMap.comp_apply,h₁,h₂]
  · rintro ⟨u,v⟩
    refine ⟨(push 1 a).hom u + (push 1 b).hom v,?_⟩
    have aa : push 1 a ≫ push 1 p = 𝟙 (H 1 X) := by rw [← compose]; exact unitMap 1
    have ab : push 1 a ≫ push 1 q = 0 := by rw [← compose]; exact constMap one_ne_zero y
    have ba : push 1 b ≫ push 1 p = 0 := by rw [← compose]; exact constMap one_ne_zero x
    have bb : push 1 b ≫ push 1 q = 𝟙 (H 1 Y) := by rw [← compose]; exact unitMap 1
    apply Prod.ext
    · change (push 1 p).hom _ = u
      rw [map_add]
      change (push 1 a ≫ push 1 p).hom u + (push 1 b ≫ push 1 p).hom v = u
      rw [aa,ba]
      simp
    · change (push 1 q).hom _ = v
      rw [map_add]
      change (push 1 a ≫ push 1 q).hom u + (push 1 b ≫ push 1 q).hom v = v
      rw [ab,bb]
      simp

theorem middle :
    FiniteDimensional ℚ (H 1 (ℂ × Cstar × Cstar)) ∧
    Module.finrank ℚ (H 1 (ℂ × Cstar × Cstar)) = 2 := by
  let _ := starPath
  let t : Cstar := ⟨1,one_ne_zero⟩
  let iso₁ := prodIso t t
  let iso₂ := prodIso (0 : ℂ) (t,t)
  let _ := SmallCircle.circle.2.1
  let _ : Subsingleton (H 1 ℂ) := SmallCircle.contracted one_ne_zero (p := (0:ℂ))
    { toFun := fun p => p.1.val • p.2
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp
      map_one_left := by intro x; simp }
  let _ : FiniteDimensional ℚ (H 1 (Cstar × Cstar)) :=
    Module.Finite.of_surjective iso₁.symm.toLinearMap iso₁.symm.surjective
  refine ⟨Module.Finite.of_surjective iso₂.symm.toLinearMap iso₂.symm.surjective,?_⟩
  rw [iso₂.finrank_eq,Module.finrank_prod,Module.finrank_zero_of_subsingleton,
      iso₁.finrank_eq,Module.finrank_prod,SmallCircle.circle.2.2]

#check prodIso
#print axioms prodIso
#check middle
#print axioms middle
end Fwd.Close

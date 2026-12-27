import Fwd.CloseBase
import Fwd.SmallCircle

open CategoryTheory P2Q P2T
noncomputable section
namespace Fwd.Close
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

abbrev Ground := (ℂ × ℂ) × Cstar
def L : Set Ground := {p | p.1.1 ≠ 0}
def R : Set Ground := {p | p.1.2 ≠ 0}
abbrev Both := ↥(L ∩ R)
abbrev Any := ↥(L ∪ R)
abbrev Shape := {p : ℂ × ℂ // p ≠ 0} × Cstar
abbrev D := Cstar × Cstar × Cstar
theorem oL : IsOpen L := isOpen_ne_fun (by fun_prop) continuous_const
theorem oR : IsOpen R := isOpen_ne_fun (by fun_prop) continuous_const
def shape : Any ≃ₜ Shape where
  toFun p := (⟨p.val.1,by
    intro h
    rcases p.property with a|b
    · exact a (congrArg Prod.fst h)
    · exact b (congrArg Prod.snd h)⟩,p.val.2)
  invFun p := ⟨(p.1.val,p.2),by
    by_cases h : p.1.val.1 = 0
    · exact Or.inr (fun h' => p.1.property (Prod.ext h h'))
    · exact Or.inl h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def both : Both ≃ₜ D where
  toFun p := (⟨p.val.1.1,p.property.1⟩,⟨p.val.1.2,p.property.2⟩,p.val.2)
  invFun p := ⟨((p.1.val,p.2.1.val),p.2.2),p.1.property,p.2.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def c : Cstar := ⟨1,one_ne_zero⟩
def sendL : C(L,D) := ⟨fun p => (⟨p.val.1.1,p.property⟩,c,c),by fun_prop⟩
def sendR : C(R,D) := ⟨fun p => (c,⟨p.val.1.2,p.property⟩,p.val.2),by fun_prop⟩
def i : C(Both,L) := Small.incl Set.inter_subset_left
def j : C(Both,R) := Small.incl Set.inter_subset_right
def a : C(L,Any) := Small.incl Set.subset_union_left
def b : C(R,Any) := Small.incl Set.subset_union_right
def proj : C(Any,Cstar) := ⟨fun p => p.val.2,by fun_prop⟩
def sec : C(Cstar,Any) := ⟨fun t => ⟨((1,1),t),Or.inl one_ne_zero⟩,by fun_prop⟩

theorem inj₀ : Function.Injective (signed 0 i j) := by
  let _ := starPath
  let _ := both.symm.pathConnectedSpace
  intro x y h
  exact zeroInj i (congrArg Prod.fst h)

theorem inj₁ : Function.Injective (signed 1 i j) := by
  let _ := starPath
  have h := congrArg (fun r => push 1 (⟨both,both.continuous⟩ : C(Both,D)) ≫ r)
    (P2Square.split c (c,c))
  rw [Category.comp_id, Preadditive.comp_add,← compose,← compose] at h
  have e : push 1 (⟨both,both.continuous⟩ : C(Both,D)) =
      push 1 i ≫ push 1 sendL + push 1 j ≫ push 1 sendR := by
    rw [← compose,← compose]
    exact h
  intro x y q
  have f : (push 1 i).hom x = (push 1 i).hom y := congrArg Prod.fst q
  have g : (push 1 j).hom x = (push 1 j).hom y := neg_injective (congrArg Prod.snd q)
  have d : (push 1 (⟨both,both.continuous⟩ : C(Both,D))).hom x = (push 1 (⟨both,both.continuous⟩ : C(Both,D))).hom y := by
    rw [e]
    simp only [ModuleCat.hom_add,ModuleCat.hom_comp,LinearMap.add_apply,LinearMap.comp_apply,f,g]
  have t := congrArg (push 1 (⟨both.symm,both.symm.continuous⟩ : C(D,Both))).hom d
  change (push 1 (⟨both,both.continuous⟩ : C(Both,D)) ≫ push 1 (⟨both.symm,both.symm.continuous⟩ : C(D,Both))).hom x =
    (push 1 (⟨both,both.continuous⟩ : C(Both,D)) ≫ push 1 (⟨both.symm,both.symm.continuous⟩ : C(D,Both))).hom y at t
  have inv : (⟨both.symm,both.symm.continuous⟩ : C(D,Both)).comp (⟨both,both.continuous⟩ : C(Both,D)) = ContinuousMap.id Both := by
    apply ContinuousMap.ext
    exact both.symm_apply_apply
  rw [← compose,inv,unitMap] at t
  exact t

def swapL : C(L,Any) := ⟨fun p => ⟨((p.val.1.1,1),p.val.2),Or.inr one_ne_zero⟩,by fun_prop⟩
def swapR : C(R,Any) := ⟨fun p => ⟨((1,p.val.1.2),p.val.2),Or.inl one_ne_zero⟩,by fun_prop⟩

def homA : a.Homotopy ((sec.comp proj).comp a) :=
  ContinuousMap.Homotopy.trans (f₁ := swapL)
    { toFun := fun p => ⟨((p.2.val.1.1,
        (1 - p.1.val) • p.2.val.1.2 + p.1.val • (1:ℂ)),p.2.val.2),Or.inl p.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; apply Subtype.ext; simp; rfl
      map_one_left := by intro x; apply Subtype.ext; simp [swapL] }
    { toFun := fun p => ⟨(((1 - p.1.val) • p.2.val.1.1 + p.1.val • (1:ℂ),1),p.2.val.2),
        Or.inr one_ne_zero⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; apply Subtype.ext; simp [swapL]
      map_one_left := by intro x; apply Subtype.ext; simp [sec,proj]; rfl }

def homB : b.Homotopy ((sec.comp proj).comp b) :=
  ContinuousMap.Homotopy.trans (f₁ := swapR)
    { toFun := fun p => ⟨(((1 - p.1.val) • p.2.val.1.1 + p.1.val • (1:ℂ),
        p.2.val.1.2),p.2.val.2),Or.inr p.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; apply Subtype.ext; simp; rfl
      map_one_left := by intro x; apply Subtype.ext; simp [swapR] }
    { toFun := fun p => ⟨((1,(1 - p.1.val) • p.2.val.1.2 + p.1.val • (1:ℂ)),p.2.val.2),
        Or.inl one_ne_zero⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; apply Subtype.ext; simp [swapR]
      map_one_left := by intro x; apply Subtype.ext; simp [sec,proj]; rfl }

theorem leftInv (n : ℕ) (hinj : Function.Injective (signed n i j)) :
    push (n+1) proj ≫ push (n+1) sec = 𝟙 (H (n+1) Any) := by
  rw [← compose,← unitMap]
  symm
  apply agree L R oL oR n hinj
  · exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom a) (g := TopCat.ofHom ((sec.comp proj).comp a))
      homA (ModuleCat.of ℚ ℚ) (n+1)
  · exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom b) (g := TopCat.ofHom ((sec.comp proj).comp b))
      homB (ModuleCat.of ℚ ℚ) (n+1)

def line : C(Cstar,Shape) := (⟨shape,shape.continuous⟩ : C(Any,Shape)).comp sec
theorem shapeInv (n : ℕ) (hinj : Function.Injective (signed n i j)) :
    push (n+1) (ContinuousMap.snd : C(Shape,Cstar)) ≫ push (n+1) line = 𝟙 (H (n+1) Shape) := by
  have e : (ContinuousMap.snd : C(Shape,Cstar)) = proj.comp (⟨shape.symm,shape.symm.continuous⟩ : C(Shape,Any)) := rfl
  rw [e,compose,line,compose,Category.assoc,← Category.assoc (push _ proj),leftInv n hinj,
    Category.id_comp,← compose]
  have inv : (⟨shape,shape.continuous⟩ : C(Any,Shape)).comp (⟨shape.symm,shape.symm.continuous⟩ : C(Shape,Any)) = ContinuousMap.id Shape := by
    apply ContinuousMap.ext
    exact shape.apply_symm_apply
  rw [inv,unitMap]

def iso (n : ℕ) (hinj : Function.Injective (signed n i j)) :
    H (n+1) Shape ≃ₗ[ℚ] H (n+1) Cstar :=
  let e : H (n+1) Shape ≅ H (n+1) Cstar :=
    { hom := push (n+1) ContinuousMap.snd
      inv := push (n+1) line
      hom_inv_id := shapeInv n hinj
      inv_hom_id := by
        rw [← compose]
        exact unitMap (n+1) }
  e.toLinearEquiv

theorem fstDegree : Function.Bijective
    (push 1 (ContinuousMap.snd : C(Shape,Cstar))).hom := (iso 0 inj₀).bijective

def second : H 2 Shape ≃ₗ[ℚ] H 2 Cstar := iso 1 inj₁

theorem vanishing : Subsingleton (H 2 Shape) :=
  ⟨fun x y => second.injective (SmallCircle.circle.1.elim (second x) (second y))⟩

#check vanishing
#print axioms vanishing
#check fstDegree
#print axioms fstDegree
#check second
#print axioms second
end Fwd.Close

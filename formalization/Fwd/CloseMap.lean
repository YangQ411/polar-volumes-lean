import Fwd.Close
import QAttach

open CategoryTheory P2Q P2T
noncomputable section
namespace Fwd.Close
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

def homeo (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : H n X ≃ₗ[ℚ] H n Y :=
  let f : C(X,Y) := ⟨e,e.continuous⟩
  let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  let u : H n X ≅ H n Y :=
    { hom := push n f
      inv := push n g
      hom_inv_id := by
        rw [← compose,show g.comp f = ContinuousMap.id X from
          ContinuousMap.ext e.symm_apply_apply,unitMap]
      inv_hom_id := by
        rw [← compose,show f.comp g = ContinuousMap.id Y from
          ContinuousMap.ext e.apply_symm_apply,unitMap] }
  u.toLinearEquiv

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def lastRead (d : Y ≃ₜ ℂ × ℂ × Cstar) : C(Y,Cstar) := ⟨fun y => (d y).2.2,by fun_prop⟩
def lastWrite (d : Y ≃ₜ ℂ × ℂ × Cstar) : C(Cstar,Y) := ⟨fun t => d.symm (0,0,t),by fun_prop⟩

def cylinder (n : ℕ) (d : Y ≃ₜ ℂ × ℂ × Cstar) : H n Y ≃ₗ[ℚ] H n Cstar :=
  let u : H n Y ≅ H n Cstar :=
    { hom := push n (lastRead d)
      inv := push n (lastWrite d)
      hom_inv_id := by
        rw [← compose,← unitMap]
        apply cylinderEq n d
        intro y
        simp [lastRead,lastWrite]
      inv_hom_id := by
        have h : (lastRead d).comp (lastWrite d) = ContinuousMap.id Cstar := by
          apply ContinuousMap.ext
          intro t
          simp [lastRead,lastWrite]
        rw [← compose,h,unitMap] }
  u.toLinearEquiv

theorem lastBijective (e : X ≃ₜ Shape) (d : Y ≃ₜ ℂ × ℂ × Cstar)
    (f : C(X,Y)) (h : ∀ x, (d (f x)).2.2 = (e x).2) :
    Function.Bijective (push 1 f).hom := by
  let g : C(X,Shape) := ⟨e,e.continuous⟩
  have hg : Function.Bijective (push 1 g).hom := (homeo 1 e).bijective
  have p : Function.Bijective (push 1 (lastRead d)).hom := (cylinder 1 d).bijective
  have eq : (lastRead d).comp f = ContinuousMap.snd.comp g := ContinuousMap.ext h
  have u : Function.Bijective (push 1 f ≫ push 1 (lastRead d)).hom := by
    rw [← compose,eq,compose]
    exact fstDegree.comp hg
  constructor
  · intro x y h
    exact u.1 (congrArg (push 1 (lastRead d)).hom h)
  · intro y
    obtain ⟨x,hx⟩ := u.2 ((push 1 (lastRead d)).hom y)
    exact ⟨x,p.1 hx⟩

theorem lastInjective (e : X ≃ₜ Shape) (d : Y ≃ₜ ℂ × ℂ × Cstar)
    (f : C(X,Y)) (h : ∀ x, (d (f x)).2.2 = (e x).2) :
    Function.Injective (push 1 f).hom :=
  (lastBijective e d f h).1

theorem quadClose :
    Subsingleton (H 2 ↥(Last ∩ (A ∪ B ∪ Mid))) ∧
    Function.Bijective (push 1 (Small.incl
      (Set.inter_subset_left (s := Last) (t := A ∪ B ∪ Mid)))).hom := by
  let _ := vanishing
  refine ⟨?_,lastBijective lastOverlap lastCoord _ lastProjection⟩
  exact ⟨fun x y => (homeo 2 lastOverlap).injective
    (vanishing.elim (homeo 2 lastOverlap x) (homeo 2 lastOverlap y))⟩

#check homeo
#print axioms homeo
#check cylinder
#print axioms cylinder
#check lastBijective
#print axioms lastBijective
#check lastInjective
#print axioms lastInjective
#check quadClose
#print axioms quadClose
end Fwd.Close

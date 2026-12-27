import Maps
import QChart
open P2T P2Q
noncomputable section
namespace P2Union
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 200000
abbrev U : Set X := A ∪ B
def j : C(A,U) := ⟨fun x => ⟨x.val, Or.inl x.property⟩, by fun_prop⟩
def k : C(B,U) := ⟨fun x => ⟨x.val, Or.inr x.property⟩, by fun_prop⟩

theorem onto {n : ℕ} (hn : n ≠ 0) : Function.Surjective (signed n incA incB) :=
  signedOnto hn aCoord bCoord iCoord ⟨1,one_ne_zero⟩ incA incB incA_proj incB_proj

theorem h1 : Function.Surjective (signed 1 incA incB) := onto one_ne_zero

theorem images {n : ℕ} (hn : n ≠ 0) :
    push n j = 0 ∧ push n k = 0 :=
  vanish hn aCoord bCoord iCoord ⟨1,one_ne_zero⟩ incA incB incA_proj incB_proj j k rfl

theorem h2Images :
    LinearMap.range (push 2 j).hom ⊔ LinearMap.range (push 2 k).hom = ⊥ := by
  rw [(images (n := 2) (by decide)).1,(images (n := 2) (by decide)).2]
  simp

/-- Isolate the two pieces of Mayer–Vietoris exactness actually needed. -/
theorem reduction
    (delta : H 2 U →ₗ[ℚ] H 1 I)
    (atUnion : LinearMap.ker delta =
      LinearMap.range (push 2 j).hom ⊔ LinearMap.range (push 2 k).hom)
    (atOverlap : LinearMap.range delta = LinearMap.ker (signed 1 incA incB)) :
    Subsingleton (H 2 U) ↔ Function.Bijective (signed 1 incA incB) := by
  have inj := LinearMap.ker_eq_bot.mp (atUnion.trans h2Images)
  constructor
  · intro h
    refine ⟨LinearMap.ker_eq_bot.mp ?_,h1⟩
    rw [← atOverlap]
    have e : delta = 0 := by
      ext x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    simp [e]
  · intro h
    have r := atOverlap.trans (LinearMap.ker_eq_bot.mpr h.1)
    have z : delta = 0 := LinearMap.range_eq_bot.mp r
    exact ⟨fun a b => inj (by rw [z]; rfl)⟩

#check U
#print axioms U
#check j
#print axioms j
#check k
#print axioms k
#check onto
#print axioms onto
#check h1
#print axioms h1
#check images
#print axioms images
#check h2Images
#print axioms h2Images
#check reduction
#print axioms reduction
end P2Union

import Attach
import QRadial
open P2Q P2T CategoryTheory
noncomputable section
namespace P2Link
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 32768

theorem linkSimply : SimplyConnectedSpace L := by
  let _ := P2Add.full
  exact radialEquiv.symm.simplyConnectedSpace

def linkIso (n : ℕ) : H n X ≅ H n L where
  hom := push n proj
  inv := push n incl
  hom_inv_id := by
    rw [← compose, ← unitMap]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom (incl.comp proj)) (g := TopCat.ofHom (ContinuousMap.id X))
      radialH (ModuleCat.of ℚ ℚ) n
  inv_hom_id := by rw [← compose, retract, unitMap]

def betti (Y : Type) [TopologicalSpace Y] (k : ℕ) : Prop :=
  FiniteDimensional ℚ (H 2 Y) ∧ Module.finrank ℚ (H 2 Y) = k
theorem transport (k : ℕ) : betti X k ↔ betti L k := by
  let e := (linkIso 2).toLinearEquiv
  unfold betti
  rw [e.finrank_eq]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,d⟩
  · rintro ⟨h,d⟩
    exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,d⟩

theorem middleOverlapZero {n : ℕ} (hn : n ≠ 0) :
    push n (P2Add.entry (S := Mid ∩ P2Union.U) (V := P2Union.U) Set.inter_subset_right) = 0 := by
  change push n (P2Union.k.comp (P2Add.entry midFactor)) = 0
  rw [compose,(P2Union.images hn).2]
  simp

#check linkSimply
#print axioms linkSimply
#check linkIso
#print axioms linkIso
#check betti
#print axioms betti
#check transport
#print axioms transport
#check middleOverlapZero
#print axioms middleOverlapZero
end P2Link

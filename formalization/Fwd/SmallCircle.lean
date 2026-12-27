import Fwd.SmallCircleBase
open CategoryTheory P2Q P2T
noncomputable section
namespace Fwd.SmallCircle
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

abbrev U := cut 1 ∪ cut (-1)
abbrev left : C(overlap,cut 1) := Small.incl Set.inter_subset_left
abbrev right : C(overlap,cut (-1)) := Small.incl Set.inter_subset_right

theorem connecting (n : ℕ) :
    ∃ δ : H (n+1) ↥U →ₗ[ℚ] H n ↥overlap, Function.Injective δ ∧
      LinearMap.range δ = LinearMap.ker (P2T.signed n left right) := by
  obtain ⟨δ,hδ,r,_⟩ := Small.openCover (cut 1) (cut (-1)) (op 1) (op (-1)) n
  refine ⟨δ,LinearMap.ker_eq_bot.mp ?_,r⟩
  have aa := contracted (Nat.succ_ne_zero n) (contract 1 one_ne_zero)
  have bb := contracted (Nat.succ_ne_zero n) (contract (-1) (by norm_num))
  apply hδ.trans
  rw [sup_eq_bot_iff]
  constructor <;> apply LinearMap.range_eq_bot.mpr <;> apply LinearMap.ext <;>
    intro x <;> rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply]

theorem signed_zero_rank :
    Module.finrank ℚ (LinearMap.range (P2T.signed 0 left right)) = 1 := by
  have l : push 0 (ContinuousMap.const ↥overlap (center 1 one_ne_zero)) = push 0 left :=
    hom 0 ((contract 1 one_ne_zero).comp (.refl left))
  have r : push 0 (ContinuousMap.const ↥overlap (center (-1) (by norm_num))) = push 0 right :=
    hom 0 ((contract (-1) (by norm_num)).comp (.refl right))
  unfold P2T.signed
  rw [← l, ← r]
  exact signedRank (reprB true) _ _

theorem cut_homology :
    Subsingleton (H 2 ↥U) ∧ FiniteDimensional ℚ (H 1 ↥U) ∧ Module.finrank ℚ (H 1 ↥U) = 1 := by
  obtain ⟨d₂,i₂,_⟩ := connecting 1
  obtain ⟨d₁,i₁,r₁⟩ := connecting 0
  have s : Subsingleton (H 1 Bool) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℚ) 1 R (TopCat.of Bool) one_ne_zero)
  let e := (retractIso 0).trans two
  have f : FiniteDimensional ℚ (H 0 ↥overlap) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have dim : Module.finrank ℚ (H 0 ↥overlap) = 2 := by
    rw [e.finrank_eq,Module.finrank_prod,Module.finrank_self]
  have k := (P2T.signed 0 left right).finrank_range_add_finrank_ker
  rw [signed_zero_rank,← r₁, LinearMap.finrank_range_of_inj i₁, dim] at k
  exact ⟨⟨fun a b => i₂ ((retractIso 1).injective (Subsingleton.elim _ _))⟩,
    Module.Finite.of_injective d₁ i₁,Nat.add_left_cancel (n := 1) k⟩

theorem circle : Subsingleton (H 2 Cstar) ∧ FiniteDimensional ℚ (H 1 Cstar) ∧
    Module.finrank ℚ (H 1 Cstar) = 1 := by
  have h := cut_homology
  unfold U at h
  rw [union_eq] at h
  exact h

#check U
#print axioms U
#check left
#print axioms left
#check right
#print axioms right
#check connecting
#print axioms connecting
#check signed_zero_rank
#print axioms signed_zero_rank
#check cut_homology
#print axioms cut_homology
#check circle
#print axioms circle
end Fwd.SmallCircle

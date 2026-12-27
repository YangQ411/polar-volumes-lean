import RoundTwo.CyclicRestriction
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

open Finset Equiv
noncomputable section
namespace RoundTwo.Pairs
variable {ι K : Type*} [DecidableEq ι] [Fintype ι] [Field K]

def sides (σ : Perm ι) : Finset (Finset ι) := univ.image (fun i => {i, σ i})

theorem counts (σ : Perm ι) (hn : 3 ≤ Fintype.card ι)
    (h : ∀ i, σ i ≠ i) (h₂ : ∀ i, σ i ≠ σ.symm i) :
    sides σ ⊆ univ.powersetCard 2 ∧ (sides σ).card = Fintype.card ι ∧
    (univ.powersetCard 2 \ sides σ).card = Fintype.card ι * (Fintype.card ι - 3) / 2 := by
  have hs : sides σ ⊆ univ.powersetCard 2 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [Ne.symm (h i)]
  have hin : Function.Injective (fun i => ({i,σ i} : Finset ι)) := by
    intro i j he
    change ({i,σ i} : Finset ι) = {j,σ j} at he
    have a : i ∈ ({j,σ j} : Finset ι) := he ▸ (show i ∈ ({i,σ i} : Finset ι) by simp)
    have b : j ∈ ({i,σ i} : Finset ι) := by rw [he]; simp
    simp at a b
    by_contra ne
    exact h₂ i ((b.resolve_left (Ne.symm ne)).symm.trans
      (σ.eq_symm_apply.mpr (a.resolve_left ne).symm))
  have hc : (sides σ).card = Fintype.card ι := card_image_of_injective _ hin
  refine ⟨hs,hc,?_⟩
  have he := card_sdiff_add_card_eq_card hs
  rw [hc,card_powersetCard,card_univ,Nat.choose_two_right] at he
  have ha : Fintype.card ι - 1 = Fintype.card ι - 3 + 2 := by omega
  rw [ha,Nat.mul_add] at he
  omega

open RoundTwo.Cyclic

omit [Fintype ι] in
theorem unique_parallel {a : ι → K × K} (nz : ∀ i, a i ≠ 0)
    (ht : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → tri (a i) (a j) (a k) ≠ 0)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (p : det (a i) (a j) = 0) (q : det (a i) (a k) = 0) : j = k := by
  by_contra hjk
  have hd := ht i j k hij hik.symm (Ne.symm hjk)
  unfold tri at hd
  rw [p,q,add_zero,sub_zero] at hd
  apply nz i
  apply Prod.ext <;> apply mul_right_cancel₀ hd <;> simp only [Prod.fst_zero,Prod.snd_zero,zero_mul]
  · unfold det at *
    linear_combination (a j).1*q - (a k).1*p
  · unfold det at *
    linear_combination (a j).2*q - (a k).2*p

def Parallel (a : ι → K × K) (s : Finset ι) : Prop :=
  ∃ i j, i ≠ j ∧ s = {i,j} ∧ det (a i) (a j) = 0

omit [Fintype ι] in
lemma other {a : ι → K × K} {s : Finset ι} (hs : Parallel a s) (i : ι) (hi : i ∈ s) :
    ∃ j, i ≠ j ∧ s = {i,j} ∧ det (a i) (a j) = 0 := by
  obtain ⟨x,y,h,rfl,d⟩ := hs
  simp at hi
  rcases hi with rfl|rfl
  · exact ⟨y,h,rfl,d⟩
  · refine ⟨x,h.symm,pair_comm x i,?_⟩
    unfold det at *
    linear_combination -d

theorem matching (a : ι → K × K) (nz : ∀ i, a i ≠ 0)
    (ht : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → tri (a i) (a j) (a k) ≠ 0)
    (s : Finset (Finset ι)) (hs : ∀ t ∈ s, Parallel a t) :
    s.card ≤ Fintype.card ι / 2 := by
  classical
  have hd : (s : Set (Finset ι)).PairwiseDisjoint id := by
    intro t h₁ u h₂ ne
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨j,hj',rfl,hp⟩ := other (hs _ h₁) i hi
    obtain ⟨k,hk',rfl,hq⟩ := other (hs _ h₂) i hj
    exact ne (by rw [unique_parallel nz ht hj' hk' hp hq])
  have hc := card_le_univ (s.biUnion id)
  rw [card_biUnion hd] at hc
  have eq : ∀ t ∈ s, (id t).card = 2 := by
    intro t ht'
    obtain ⟨i,j,hij,rfl,_⟩ := hs t ht'
    simp [hij]
  rw [sum_congr rfl eq] at hc
  simp at hc
  omega
end RoundTwo.Pairs

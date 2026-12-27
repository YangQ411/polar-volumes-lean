import RoundTwo.CData
import RoundTwo.Pairs
import RoundTwo.JetsInterpolation

/-! # Counting the retained local dimensions

Pairs are unordered. A side receives dimension one. Every other pair receives four,
except that a parallel pair receives one at e=1 and is omitted at e=2.
All accounting identities are additive.
-/
noncomputable section
namespace RoundTwo.Loss
open Finset Jets
variable {n : ℕ} (P : CData n)

def pairs (n : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard 2

def parallel : Finset (Finset (Fin n)) := by
  classical
  exact (pairs n).filter (Pairs.Parallel P.a)

theorem matching : (parallel P).card ≤ n / 2 := by
  classical
  simpa only [Fintype.card_fin] using Pairs.matching P.a P.nz P.tri (parallel P)
    (fun _ ht => (mem_filter.mp ht).2)

theorem side_finite {t : Finset (Fin n)} (hs : t ∈ Pairs.sides P.σ) : t ∉ parallel P := by
  classical
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  intro hp
  obtain ⟨j,hij,hp',hz⟩ := Pairs.other (mem_filter.mp hp).2 i (by simp)
  have hj : j ∈ ({i,P.σ i} : Finset (Fin n)) := by rw [hp']; simp
  simp only [mem_insert, mem_singleton, hij.symm, false_or] at hj
  subst j
  exact (P.adj i).ne' hz

def selected (e : ℕ) := (pairs n).filter (fun t => e ≤ 1 ∨ t ∉ parallel P)

def useJet (e : ℕ) (t : Finset (Fin n)) : Bool :=
  decide (t ∉ Pairs.sides P.σ ∧ (e = 0 ∨ t ∉ parallel P))

def full (e : ℕ) (t : ↥(selected P e)) := useJet P e t.val

def J (e : ℕ) := ∑ t : ↥(selected P e), if full P e t then 4 else 1

def J₀ (n : ℕ) := n + 4 * (n * (n-3) / 2)
def lost (e : ℕ) := if e = 0 then 0 else if e = 1 then 3 else 4

theorem counts : Pairs.sides P.σ ⊆ pairs n ∧ (Pairs.sides P.σ).card = n ∧
    (pairs n \ Pairs.sides P.σ).card = n * (n-3) / 2 := by
  simpa only [Fintype.card_fin, pairs] using Pairs.counts P.σ
    (by simpa using P.hn) P.ne (fun i => (P.neighbors i).symm)

include P in
theorem base_count : J₀ n + 3*n = 4 * (pairs n).card := by
  obtain ⟨h,hc,hn⟩ := counts P
  have hs := card_sdiff_add_card_eq_card h
  rw [hc,hn] at hs
  unfold J₀
  omega

theorem retained (e : ℕ) : J P e + lost e * (parallel P).card = J₀ n := by
  classical
  let w := fun t => if useJet P e t then 4 else 1
  let r := fun t => e ≤ 1 ∨ t ∉ parallel P
  have hJ : J P e = ∑ t ∈ pairs n, if r t then w t else 0 := by
    rw [← sum_filter]
    exact sum_attach (selected P e) w
  have pointwise : ∀ t ∈ pairs n,
      (if r t then w t else 0) + (if t ∈ Pairs.sides P.σ then 3 else 0) +
        (if t ∈ parallel P then lost e else 0) = 4 := by
    intro t _
    by_cases hs : t ∈ Pairs.sides P.σ
    · simp [w, r, useJet, hs, side_finite P hs]
    by_cases hp : t ∈ parallel P
    · by_cases h₀ : e = 0
      · simp [w, r, useJet, hs, hp, h₀, lost]
      by_cases h₁ : e = 1
      · simp [w, r, useJet, hs, hp, h₁, lost]
      have h₂ : ¬ e ≤ 1 := by omega
      simp [w, r, hs, hp, h₀, h₁, h₂, lost]
    · simp [w, r, useJet, hs, hp]
  have he := sum_congr (show pairs n = pairs n from rfl) pointwise
  have hs (s : Finset (Finset (Fin n))) (h : s ⊆ pairs n) :
      (pairs n).filter (· ∈ s) = s := by
    ext t
    exact mem_filter.trans ⟨And.right,fun ht => ⟨h ht,ht⟩⟩
  have hp : parallel P ⊆ pairs n := filter_subset _ _
  rw [sum_add_distrib, sum_add_distrib, ← hJ, ← sum_filter, ← sum_filter,
    hs _ (counts P).1, hs _ hp, (show (∑ _t ∈ Pairs.sides P.σ, 3) = 3*n by
      simp [(counts P).2.1,Nat.mul_comm])] at he
  simp only [sum_const,smul_eq_mul] at he
  rw [Nat.mul_comm _ (lost e), Nat.mul_comm _ 4, ← base_count P] at he
  omega

theorem baseline : J₀ n + budget n = P.m ^ 2 := by
  have hc := base_count P
  rw [pairs, card_powersetCard, card_univ, Fintype.card_fin] at hc
  have ht : n * (n-1) = n.choose 2 * 2 := by
    have hn := P.hn
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.choose_one_right] using
      Nat.add_one_mul_choose_eq (n-1) 1
  have hn : n = (n-3)+3 := by have := P.hn; omega
  generalize n-3 = k at hn
  subst n
  unfold budget CData.m
  rw [show k+3-3=k by omega, show 2*(k+3)-4=2*k+2 by omega]
  rw [show k+3-1=k+2 by omega] at ht
  ring_nf at ht hc ⊢
  omega

theorem compensation (e : ℕ) (he : e ≤ 2) :
    (P.m-e)^2 + lost e * (parallel P).card ≤ P.m^2 := by
  have hp := matching P
  have hn := P.hn
  have hm : P.m = 2*n-4 := rfl
  have hm2 : 2 ≤ P.m := by omega
  rcases show e = 0 ∨ e = 1 ∨ e = 2 by omega with rfl|rfl|rfl
  · simp [lost]
  · have h : (P.m-1)^2 + (4*n-9) = P.m^2 := by
      have h' : 4*n-9 = 2*(P.m-1)+1 := by omega
      rw [h',show P.m^2=(P.m-1+1)^2 by rw [Nat.sub_add_cancel (by omega : 1 ≤ P.m)]]
      ring
    simp only [lost, one_ne_zero, ite_false, ite_true]
    omega
  · have h : (P.m-2)^2 + (8*n-20) = P.m^2 := by
      have h' : 8*n-20 = 4*(P.m-2)+4 := by omega
      rw [h',show P.m^2=(P.m-2+2)^2 by rw [Nat.sub_add_cancel hm2]]
      ring
    norm_num [lost]
    omega

theorem target_bound (e : ℕ) (he : e ≤ 2) : (P.m-e)^2 ≤ J P e + budget n := by
  have h := compensation P e he
  rw [← baseline P, ← retained P e] at h
  omega

end RoundTwo.Loss

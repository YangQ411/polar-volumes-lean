import RoundTwo.DNodeCoord
import RoundTwo.JetsInterpolation
import RoundTwo.LossCount

noncomputable section
namespace RoundTwo.DPair
open MvPolynomial Gen Finset Jets
variable {n : ℕ}
abbrev P (n : ℕ) := ↥(Loss.pairs (n+3))

theorem choose_spec (n : ℕ) :
    ∃ s : Selection (Index n) (P n), ∀ p, s.pair p = p.val :=
  selection_exists (fun p : P n => p.val) Subtype.val_injective
    (fun p => (mem_powersetCard.mp p.property).2)

def sel (n : ℕ) := Classical.choose (choose_spec n)
abbrev i (p : P n) := (sel n).i p
abbrev j (p : P n) := (sel n).j p
theorem ne (p : P n) : i p ≠ j p := (sel n).ne p
theorem pair (p : P n) : ({i p,j p} : Finset (Index n)) = p.val :=
  Classical.choose_spec (choose_spec n) p

theorem side (p : P n) : Adj (i p) (j p) ↔ p.val ∈ Pairs.sides (σ n) := by
  rw [← pair p]
  constructor
  · rintro (h|h)
    · exact mem_image.mpr ⟨i p,mem_univ _, by rw [h]⟩
    · exact mem_image.mpr ⟨j p,mem_univ _, by rw [h,pair_comm]⟩
  intro h
  obtain ⟨r,_,hr⟩ := mem_image.mp h
  have h₁ : r ∈ ({i p,j p} : Finset (Index n)) := by rw [← hr]; simp
  have h₂ : σ n r ∈ ({i p,j p} : Finset (Index n)) := by rw [← hr]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  have ht : σ n r ≠ r := Cyclic.rotate_ne n r
  unfold Adj
  grind

theorem counts (n : ℕ) :
    Pairs.sides (σ n) ⊆ Loss.pairs (n+3) ∧ (Pairs.sides (σ n)).card = n+3 ∧
      (Loss.pairs (n+3) \ Pairs.sides (σ n)).card = (n+3)*n/2 := by
  simpa [Loss.pairs,Index] using Pairs.counts (σ n) (by simp)
    (Cyclic.rotate_ne n) (fun r => (Cyclic.rotate_neighbors_ne n r).symm)

theorem sum_lengths (n : ℕ) :
    (∑ p : P n, if Adj (i p) (j p) then 1 else 4) = Loss.J₀ (n+3) := by
  classical
  let w := fun t => if t ∈ Pairs.sides (σ n) then 1 else 4
  have h : (∑ p : P n, if Adj (i p) (j p) then 1 else 4) =
      ∑ t ∈ Loss.pairs (n+3), w t := by
    simp_rw [side]
    exact sum_attach _ w
  rw [h,← sum_sdiff (counts n).1]
  have hl : (∑ t ∈ Loss.pairs (n+3) \ Pairs.sides (σ n), w t) =
      ∑ _t ∈ Loss.pairs (n+3) \ Pairs.sides (σ n), 4 :=
    sum_congr rfl (fun _ ht => ite_eq_right (mem_sdiff.mp ht).2)
  have hr : (∑ t ∈ Pairs.sides (σ n), w t) = ∑ _t ∈ Pairs.sides (σ n), 1 :=
    sum_congr rfl (fun _ ht => ite_eq_left ht)
  rw [hl,hr]
  simp [Loss.J₀,(counts n).2.1,(counts n).2.2,Nat.mul_comm,Nat.add_comm]

variable {k : Type} [Field k] {a : Index n → k × k}
abbrev point (a : Index n → k × k) (p : P n) := DNode.cross a (i p) (j p)
abbrev ideals (a : Index n → k × k) (p : P n) := DNode.J a (i p) (j p)

theorem member (ha : General a) (p : P n) (r : Index n) :
    eval (point a p) (Cyclic.l (a r)) = 0 ↔ r ∈ p.val := by
  rw [← pair p,mem_insert,mem_singleton]
  constructor
  · intro h
    by_contra! ht
    exact DNode.third ha _ _ (ne p) r ht.1 ht.2 h
  · rintro (rfl|rfl)
    · exact DNode.left ha _ _ (ne p)
    · exact DNode.right ha _ _ (ne p)

theorem distinct (ha : General a) : Function.Injective (point a) := by
  intro p q eq
  apply Subtype.ext
  ext r
  rw [← member ha,← member ha,eq]

theorem kill [CharZero k] (a : Index n → k × k) (p : P n) :
    (N a * D a)^2 ∈ ideals a p := by
  have hd : Cyclic.l (a (i p)) ∣ N a * D a :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ (i p))) _
  have hh : DNode.h (i p) (j p) ≤ 2 := by unfold DNode.h; split <;> decide
  have he := (pow_dvd_pow _ hh).trans (pow_dvd_pow_of_dvd hd 2)
  exact Ideal.mem_of_dvd _ he (Ideal.subset_span (by simp))

end RoundTwo.DPair

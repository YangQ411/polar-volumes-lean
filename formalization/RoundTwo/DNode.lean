import RoundTwo.DNodeIdeal
import RoundTwo.DNodeMatrix

/-! # Exact transverse-node factors for the affine critical ideal -/
noncomputable section
namespace RoundTwo.DNode
open MvPolynomial Gen Finset
open Cyclic (l det omitPair lineCoeff)

variable {n : ℕ} {k : Type} [Field k]
local notation "S" => MvPolynomial (Fin 2) k

def rest (a : Index n → k × k) (i j : Index n) := ∏ t ∈ omitPair i j, l (a t)
def far (i : Index n) := (omitPair i (σ n i)).erase ((σ n).symm i)

theorem far_iff {i j : Index n} (hij : i ≠ j) : j ∈ far i ↔ ¬ Adj i j := by
  simp only [far, omitPair, mem_erase, mem_univ, and_true, Adj, not_or]
  constructor
  · rintro ⟨h,h',_⟩
    exact ⟨h', fun e => h ((σ n).eq_symm_apply.mpr e.symm)⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun e => h' ((σ n).eq_symm_apply.mp e).symm, h, hij.symm⟩

variable {a : Index n → k × k} {i j : Index n}

theorem denominator (hij : i ≠ j) : D a = l (a i) * l (a j) * rest a i j := by
  rw [mul_assoc, rest, omitPair, mul_prod_erase _ (fun r => l (a r)) (by simp [hij.symm]),
    mul_prod_erase _ (fun r => l (a r)) (mem_univ i)]
  rfl

theorem rest_ne (ha : General a) (hij : i ≠ j) :
    eval (cross a i j) (rest a i j) ≠ 0 := by
  rw [rest, map_prod]
  apply prod_ne_zero_iff.mpr
  intro r hr
  simp [omitPair] at hr
  exact third ha i j hij r hr.2 hr.1

theorem split_unique {x : Fin 2 → k} {b c : k × k} (hd : det b c ≠ 0)
    (hb : eval x (l b) = 0) (hc : eval x (l c) = 0)
    {A B E G : S} (he : l b * A + l c * B = l c * G + l b * E) :
    eval x A = eval x E := by
  have h (s : Fin 2) := congrArg (fun f : S => eval x (pderiv s f)) he
  simp only [map_add, pderiv_mul, map_mul, hb, hc, zero_mul, add_zero] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show eval x (pderiv 0 (l c) * pderiv 1 (l b) -
    pderiv 0 (l b) * pderiv 1 (l c)) * (eval x A - eval x E) = 0 from ?_)).resolve_left
    (transverse (x := x) hd)
  rw [map_sub, map_mul, map_mul]
  linear_combination eval x (pderiv 0 (l c)) * h 1 - eval x (pderiv 1 (l c)) * h 0

variable [CharZero k]

theorem coeff_ne (ha : General a) (i : Index n) :
    lineCoeff (σ n) a i ≠ 0 := by
  apply Cyclic.lineCoeff_ne
  apply ha.tri _ _ _ _ (Cyclic.rotate_neighbors_ne n i).symm (Cyclic.rotate_ne n i)
  intro e
  exact Cyclic.rotate_ne n i ((σ n).symm_apply_eq.mp e).symm

theorem restrict_aff (a : Index n → k × k) (i : Index n) :
    ∃ A : S, N a = l (a i) * A + C (lineCoeff (σ n) a i) * ∏ r ∈ far i, l (a r) := by
  obtain ⟨A,hA⟩ := Cyclic.restriction_dvd (σ n) a 0 i (Cyclic.rotate_ne n)
  have he := congrArg Cyclic.Zchart hA
  have hc (q : k) : Cyclic.Zchart (C q) = C q := by simp [Cyclic.Zchart]
  simp only [map_sub, map_mul, map_prod, Cyclic.Zchart_L, hc] at he
  exact ⟨Cyclic.Zchart A, sub_eq_iff_eq_add.mp he⟩

theorem neighbor_ne (ha : General a) (hij : i ≠ j) (adj : Adj i j) :
    eval (cross a i j) (N a) ≠ 0 := by
  obtain ⟨A,he⟩ := restrict_aff a i
  rw [he, map_add, map_mul, left ha i j hij, zero_mul, zero_add,
    map_mul, eval_C, map_prod]
  refine mul_ne_zero (coeff_ne ha i) (prod_ne_zero_iff.mpr ?_)
  intro r hr
  have hri := (mem_erase.mp (mem_erase.mp (mem_erase.mp hr).2).2).1
  exact third ha i j hij r hri (fun eq => (far_iff hij).mp (eq ▸ hr) adj)

theorem half_split (ha : General a) (hij : i ≠ j) (nadj : ¬ Adj i j) :
    ∃ A B : S, N a = l (a i) * A + l (a j) * B ∧ eval (cross a i j) B ≠ 0 := by
  obtain ⟨A,he⟩ := restrict_aff a i
  refine ⟨A,C (lineCoeff (σ n) a i) * ∏ r ∈ (far i).erase j, l (a r),?_,?_⟩
  · rw [mul_left_comm (l (a j)), mul_prod_erase _ (fun r => l (a r)) ((far_iff hij).mpr nadj)]
    exact he
  · rw [map_mul, eval_C, map_prod]
    refine mul_ne_zero (coeff_ne ha i) (prod_ne_zero_iff.mpr ?_)
    intro r hr
    obtain ⟨hrj,hr⟩ := mem_erase.mp hr
    have hri := (mem_erase.mp (mem_erase.mp (mem_erase.mp hr).2).2).1
    exact third ha i j hij r hri hrj

theorem split (ha : General a) (hij : i ≠ j) (nadj : ¬ Adj i j) :
    ∃ A B : S, N a = l (a i) * A + l (a j) * B ∧
      eval (cross a i j) A ≠ 0 ∧ eval (cross a i j) B ≠ 0 := by
  obtain ⟨A,B,h,hB⟩ := half_split ha hij nadj
  obtain ⟨G,E,g,hE⟩ := half_split ha hij.symm (fun e => nadj (Or.symm e))
  refine ⟨A,B,h,?_,hB⟩
  rw [split_unique (ha.pair i j hij) (left ha i j hij) (right ha i j hij) (h.symm.trans g)]
  rwa [unique ha j i hij.symm _ (right ha i j hij) (left ha i j hij)]

theorem certificate (ha : General a) (hij : i ≠ j) : Cert (I a) (J a i j) (cross a i j) := by
  by_cases adj : Adj i j
  · simp only [J,h,ite_eq_left adj,pow_one]
    exact linear_cert (ha.pair i j hij) (left ha i j hij) (rest_ne ha hij)
      (denominator hij) (neighbor_ne ha hij adj)
  · simp only [J,h,ite_eq_right adj]
    obtain ⟨A,B,hN,hA,hB⟩ := split ha hij adj
    exact quadratic_cert (ha.pair i j hij) (left ha i j hij) (right ha i j hij)
      (rest_ne ha hij) (denominator hij) hN hA hB

theorem node (ha : General a) (i j : Index n) (hij : i ≠ j) :
    I a ≤ J a i j ∧
    (∃ T : S, (∀ x : Fin 2 → k, eval x (l (a i)) = 0 → eval x (l (a j)) = 0 →
      eval x T ≠ 0) ∧ ∀ f ∈ J a i j, T*f ∈ I a) ∧
    Module.Finite k (S ⧸ J a i j) ∧
    Module.finrank k (S ⧸ J a i j) = (if Adj i j then 1 else 4) := by
  obtain ⟨h,T,ht,hm⟩ := certificate ha hij
  refine ⟨h,⟨T,?_,hm⟩,dimension ha hij⟩
  intro x hi hj
  rwa [unique ha i j hij x hi hj]

end RoundTwo.DNode

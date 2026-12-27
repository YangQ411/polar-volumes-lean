import Strengthening.LineRestrict
import Strengthening.LineWronskian

/-! Constant slacks and exact degree of the restricted denominator. -/
noncomputable section
namespace Strengthening.Line
open RoundTwo Polynomial Finset
variable {n : ℕ} (P : CData n) (a u : Fin 2 → ℚ)

def dot (v : ℚ × ℚ) (u : Fin 2 → ℚ) := v.1 * u 0 + v.2 * u 1

theorem det_zero {x y : ℚ × ℚ} {u : Fin 2 → ℚ} (hu : u ≠ 0)
    (hx : dot x u = 0) (hy : dot y u = 0) : Cyclic.det x y = 0 := by
  unfold dot at hx hy
  unfold Cyclic.det
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      funext i
      fin_cases i
      · exact h0
      · exact h1
    apply (mul_eq_zero.mp (show (x.1 * y.2 - x.2 * y.1) * u 1 = 0 by
      linear_combination x.1 * hy - y.1 * hx)).resolve_right h1
  · apply (mul_eq_zero.mp (show (x.1 * y.2 - x.2 * y.1) * u 0 = 0 by
      linear_combination y.2 * hx - x.2 * hy)).resolve_right h0

def fixed := univ.filter fun i => dot (P.a i) u = 0

theorem few_fixed (hu : u ≠ 0) : (fixed P u).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  apply P.tri i j k hij hik.symm hjk.symm
  have fi := (mem_filter.mp hi).2
  have fj := (mem_filter.mp hj).2
  have fk := (mem_filter.mp hk).2
  rw [Cyclic.tri,det_zero hu fj fk,det_zero hu fi fj,det_zero hu fi fk]
  norm_num

theorem slack_eq (i : Fin n) : slack P a u i =
    C (1 - dot (P.a i) a) - C (dot (P.a i) u) * X := by
  simp only [slack,Cyclic.l,dot,map_one,map_sub,map_add,map_mul,res_C,res_X]
  ring

theorem slack_degree (i : Fin n) :
    (slack P a u i).natDegree = if dot (P.a i) u ≠ 0 then 1 else 0 := by
  rw [slack_eq]
  split
  next h =>
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    · rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C]
      simpa using h
  next h => simp [not_ne_iff.mp h]

theorem slack_root (i : Fin n) (hi : dot (P.a i) u ≠ 0) :
    ∃ c : ℚ, eval c (slack P a u i) = 0 := by
  refine ⟨(1-dot (P.a i) a) / dot (P.a i) u, ?_⟩
  rw [slack_eq, eval_sub, eval_C, eval_mul, eval_C, eval_X, mul_div_cancel₀ _ hi, sub_self]

theorem prod_slack : den P a u = ∏ i, slack P a u i := by
  simp only [den,Cyclic.D,map_prod,slack]

theorem den_degree (hd : den P a u ≠ 0) :
    (den P a u).natDegree + (fixed P u).card = n := by
  rw [prod_slack] at hd ⊢
  rw [natDegree_prod _ _ (prod_ne_zero_iff.mp hd)]
  simp_rw [slack_degree]
  rw [sum_boole,Nat.cast_id,add_comm]
  simpa only [fixed,Ne,card_univ,Fintype.card_fin] using
    (card_filter_add_card_filter_not (s := univ) (fun i => dot (P.a i) u = 0))

end Strengthening.Line


/-! Evaluation at a rational support and elimination in the distinct-root case. -/
noncomputable section
namespace Strengthening.Line
open RoundTwo Polynomial Finset
variable {n : ℕ} (P : CData n) (a u : Fin 2 → ℚ)

def tailProd (i : Fin n) (c : ℚ) := ∏ j ∈ univ.erase i, eval c (slack P a u j)

theorem support (i : Fin n) (c : ℚ) (hc : eval c (slack P a u i) = 0) :
    eval c (den P a u) = 0 ∧
    eval c (grad P a u 0) = eval c (num P a u) * tailProd P a u i c * (P.a i).1 ∧
    eval c (grad P a u 1) = eval c (num P a u) * tailProd P a u i c * (P.a i).2 := by
  let R := ∏ j ∈ univ.erase i, Cyclic.l (P.a j)
  have e : Cyclic.D P.a = Cyclic.l (P.a i) * R :=
    (mul_prod_erase univ (fun j => Cyclic.l (P.a j)) (mem_univ i)).symm
  have hr : eval c (res a u R) = tailProd P a u i c := by
    simp only [R,map_prod,eval_prod,tailProd,slack]
  have hd : eval c (den P a u) = 0 := by
    rw [den,e,map_mul,eval_mul,hc,zero_mul]
  have h (j : Fin 2) : eval c (grad P a u j) =
      -(eval c (num P a u) * (eval c (res a u (MvPolynomial.pderiv j (Cyclic.l (P.a i)))) *
        tailProd P a u i c)) := by
    rw [grad,Cyclic.F,map_sub,map_mul,map_mul,eval_sub,eval_mul,eval_mul,hd,zero_mul,zero_sub]
    rw [e,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,eval_add,eval_mul,eval_mul,hc,zero_mul,hr]
    simp [num]
  refine ⟨hd,?_,?_⟩
  · rw [h]
    simp [Cyclic.l,MvPolynomial.pderiv_X]
    ring
  · rw [h]
    simp [Cyclic.l,MvPolynomial.pderiv_X]
    ring

theorem support_num (i : Fin n) (c : ℚ) (hc : eval c (slack P a u i) = 0)
    (hs : ∀ j, j ≠ i → eval c (slack P a u j) ≠ 0) :
    eval c (num P a u) ≠ 0 ∧ tailProd P a u i c ≠ 0 := by
  let φ := (evalRingHom c).comp ((res a u).comp Cyclic.Zchart)
  have hl (k : Fin n) : φ (P.L k) = eval c (slack P a u k) := by
    simp only [φ,RingHom.comp_apply,CData.L,Cyclic.Zchart_L,slack]
    rfl
  have he : φ P.N = Cyclic.lineCoeff P.σ P.a i *
      ∏ k ∈ (Cyclic.omitPair i (P.σ i)).erase (P.σ.symm i), eval c (slack P a u k) := by
    rw [CData.N,Cyclic.restriction P.σ P.a P.apex i P.ne φ ((hl i).trans hc)]
    have hq (x : ℚ) : φ (MvPolynomial.C x) = x := by simp [φ,Cyclic.Zchart,res]
    rw [hq]
    congr 1
    exact prod_congr rfl (fun k _ => hl k)
  constructor
  · change φ P.N ≠ 0
    rw [he]
    apply mul_ne_zero (P.coeff i)
    apply prod_ne_zero_iff.mpr
    intro k hk
    exact hs k (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
  · exact prod_ne_zero_iff.mpr fun j hj => hs j (mem_erase.mp hj).1

theorem eliminate_top (g h : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (hg : g.natDegree ≤ m) (hh : h.natDegree ≤ m)
    (eg : aeval t g = 0) (eh : aeval t h = 0)
    (indep : ∀ r s : ℚ, C r * g + C s * h = 0 → r = 0 ∧ s = 0) :
    ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ m-1 ∧ aeval t p = 0 := by
  obtain ⟨r,s,hnz,hc⟩ : ∃ r s : ℚ, (r ≠ 0 ∨ s ≠ 0) ∧ r * g.coeff m + s * h.coeff m = 0 := by
    by_cases he : g.coeff m = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [he]⟩
    · exact ⟨-h.coeff m,g.coeff m,Or.inr he,by ring⟩
  refine ⟨C r * g + C s * h,fun e => hnz.elim (· (indep r s e).1) (· (indep r s e).2),?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    by_cases he : i = m
    · rwa [he]
    · rw [coeff_eq_zero_of_natDegree_lt (show g.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show h.natDegree < i by omega)]
      ring
  · rw [map_add,map_mul,map_mul,eg,eh,mul_zero,mul_zero,add_zero]

end Strengthening.Line

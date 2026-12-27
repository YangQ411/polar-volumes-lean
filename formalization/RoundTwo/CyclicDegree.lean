import RoundTwo.CyclicRestriction
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases

/-! # Padded homogeneous degrees, affine degree bounds and partial derivatives -/

noncomputable section
namespace RoundTwo.Cyclic

open MvPolynomial Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι)

theorem homogeneous_L (v : R × R) : (L v).IsHomogeneous 1 :=
  (isHomogeneous_X _ _).sub
    (((isHomogeneous_X _ _).C_mul _).add ((isHomogeneous_X _ _).C_mul _))

omit [Fintype ι] [DecidableEq ι] in
theorem homogeneous_product (s : Finset ι) :
    (∏ i ∈ s, L (a i)).IsHomogeneous s.card := by
  simpa using IsHomogeneous.prod s (fun i => L (a i)) (fun _ => 1)
    (fun _ _ => homogeneous_L _)

omit [DecidableEq ι] in
theorem homogeneous_Dh : (Dh a).IsHomogeneous (Fintype.card ι) := by
  simpa only [Dh, card_univ] using homogeneous_product a univ

omit [DecidableEq ι] in
theorem degree_Dh [Nontrivial R] : (Dh a).totalDegree = Fintype.card ι := by
  apply (homogeneous_Dh a).totalDegree
  intro e
  have h := congrArg (eval ![(0 : R), 0, 1]) e
  simp [Dh, L] at h

theorem homogeneous_term (i j : ι) :
    (triangleTerm a o i j).IsHomogeneous (Fintype.card ι - 3) := by
  by_cases hi : o = i
  · subst o
    rw [triangleTerm, (tri_repeat _ _).1, map_zero, zero_mul]
    exact isHomogeneous_zero _ _ _
  by_cases hj : o = j
  · subst o
    rw [triangleTerm, (tri_repeat _ _).2.1, map_zero, zero_mul]
    exact isHomogeneous_zero _ _ _
  by_cases hij : j = i
  · subst j
    rw [triangleTerm, (tri_repeat _ _).2.2, map_zero, zero_mul]
    exact isHomogeneous_zero _ _ _
  have h : ((omitPair i j).erase o).card = Fintype.card ι - 3 := by
    rw [card_erase_of_mem (by simp [omitPair, hi, hj]), omitPair,
      card_erase_of_mem (by simp [hij]), card_erase_of_mem (mem_univ i), card_univ]
    omega
  rw [← h]
  exact (homogeneous_product a _).C_mul _

theorem homogeneous_derivative {τ : Type*} (j : τ) {p : MvPolynomial τ R}
    {n : ℕ} (h : p.IsHomogeneous n) : (pderiv j p).IsHomogeneous (n - 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have he := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at he
  simp only [one_smul, Pi.one_apply] at he
  omega

theorem homogeneous_cross {τ : Type*} (j : τ) {p q : MvPolynomial τ R}
    {n m : ℕ} (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous m) :
    (p * pderiv j q).IsHomogeneous (n + m - 1) := by
  by_cases e : m = 0
  · subst m
    have hq₀ := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hq)
    rw [hq₀, pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  rw [show n + m - 1 = n + (m - 1) by omega]
  exact hp.mul (homogeneous_derivative _ hq)

theorem Zchart_pderiv (j : Fin 2) (p : MvPolynomial (Fin 3) R) :
    Zchart (pderiv j.castSucc p) = pderiv j (Zchart p) := by
  have hX (k : Fin 3) : Zchart (pderiv j.castSucc (X k : MvPolynomial (Fin 3) R)) =
      pderiv j (Zchart (X k)) := by
    fin_cases j <;> fin_cases k <;> simp [Zchart, pderiv_X]
  induction p using MvPolynomial.induction_on with
  | C x => simp [Zchart]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem degree_Zchart {p : MvPolynomial (Fin 3) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (Zchart p).totalDegree ≤ n := by
  rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [Zchart, eval₂Hom_monomial, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [hp.degree_eq_sum_deg_support hd]
  apply sum_le_sum
  intro i _
  have hi : (![X 0, X 1, 1] i : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
    fin_cases i
    · exact (isHomogeneous_X _ _).totalDegree_le
    · exact (isHomogeneous_X _ _).totalDegree_le
    · simp
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hi).trans (le_of_eq (mul_one _)))

omit [DecidableEq ι] in
theorem degree_D_le : (D a).totalDegree ≤ Fintype.card ι := by
  rw [← Zchart_Dh]
  exact degree_Zchart (homogeneous_Dh a)

omit [DecidableEq ι] in
theorem degree_partial_D (j : Fin 2) :
    (pderiv j (D a)).totalDegree ≤ Fintype.card ι - 1 := by
  rw [← Zchart_Dh, ← Zchart_pderiv]
  exact degree_Zchart (homogeneous_derivative _ (homogeneous_Dh a))

theorem l_not_zero (v : R × R) [Nontrivial R] : l v ≠ 0 := by
  intro e
  have he := congrArg (eval (fun _ => (0 : R))) e
  simp [l] at he

theorem degree_l {v : R × R} (hv : v ≠ 0) : (l v).totalDegree = 1 := by
  have h := degree_Zchart (homogeneous_L v)
  rw [Zchart_L] at h
  by_contra e
  have he := totalDegree_eq_zero_iff_eq_C.mp (show (l v).totalDegree = 0 by omega)
  have h₀ := congrArg (pderiv 0) he
  have h₁ := congrArg (pderiv 1) he
  simp [l, pderiv_X] at h₀ h₁
  exact hv (Prod.ext h₀ h₁)

omit [DecidableEq ι] in
theorem degree_D [IsDomain R] (ha : ∀ i, a i ≠ 0) :
    (D a).totalDegree = Fintype.card ι := by
  classical
  suffices h : ∀ s : Finset ι, (∏ i ∈ s, l (a i)).totalDegree = s.card by
    simpa only [D, card_univ] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi,
      totalDegree_mul_of_isDomain (l_not_zero _) (prod_ne_zero_iff.mpr (fun _ _ => l_not_zero _)),
      degree_l (ha i), ih, add_comm]

variable [Algebra ℚ R]

theorem homogeneous_Nh : (Nh σ a o).IsHomogeneous (Fintype.card ι - 3) :=
  (IsHomogeneous.sum _ _ _ (fun i _ => homogeneous_term a o i (σ i))).C_mul _

theorem homogeneous_Fh (j : Fin 3) (hn : 3 ≤ Fintype.card ι) :
    (Fh σ a o j).IsHomogeneous (2 * Fintype.card ι - 4) := by
  have h := homogeneous_cross j (homogeneous_Dh a) (homogeneous_Nh σ a o)
  have h' := homogeneous_cross j (homogeneous_Nh σ a o) (homogeneous_Dh a)
  rw [show Fintype.card ι + (Fintype.card ι - 3) - 1 = 2 * Fintype.card ι - 4 by omega] at h
  rw [show Fintype.card ι - 3 + Fintype.card ι - 1 = 2 * Fintype.card ι - 4 by omega] at h'
  exact h.sub h'

theorem Zchart_Fh (j : Fin 2) : Zchart (Fh σ a o j.castSucc) = F σ a o j := by
  simp only [F, Fh, N, map_sub, map_mul, Zchart_pderiv, Zchart_Dh]

theorem degree_N : (N σ a o).totalDegree ≤ Fintype.card ι - 3 :=
  degree_Zchart (homogeneous_Nh σ a o)

theorem degree_partial_N (j : Fin 2) :
    (pderiv j (N σ a o)).totalDegree ≤ Fintype.card ι - 4 := by
  rw [N, ← Zchart_pderiv]
  exact degree_Zchart (homogeneous_derivative _ (homogeneous_Nh σ a o))

theorem degree_F (j : Fin 2) (hn : 3 ≤ Fintype.card ι) :
    (F σ a o j).totalDegree ≤ 2 * Fintype.card ι - 4 := by
  rw [← Zchart_Fh]
  exact degree_Zchart (homogeneous_Fh σ a o _ hn)

end RoundTwo.Cyclic

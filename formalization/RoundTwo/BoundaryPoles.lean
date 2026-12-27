import RoundTwo.DBase
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Finset Gen

variable {n : ℕ} {k : Type} [Field k] [CharZero k]
    (a : Index n → k × k) (x : Fin 3 → k)

omit [CharZero k] in
theorem row_nonzero (g : General a) (i : Index n) :
    (a i).1 ≠ 0 ∨ (a i).2 ≠ 0 := by
  by_contra! h
  have hp := g.pair _ _ (Cyclic.rotate_ne n i)
  simp [Cyclic.det,h.1,h.2] at hp

theorem prev_ne (i : Index n) : (σ n).symm i ≠ i := by
  intro h
  exact Cyclic.rotate_ne n i ((σ n).symm_apply_eq.mp h).symm

omit [CharZero k] in
theorem triple_ne (g : General a) (i : Index n) :
    Cyclic.tri (a ((σ n).symm i)) (a i) (a (σ n i)) ≠ 0 :=
  g.tri _ _ _ (prev_ne i) (Cyclic.rotate_neighbors_ne n i).symm (Cyclic.rotate_ne n i)

theorem single_pole (i : Index n) (hi : eval x (Cyclic.L (a i)) = 0)
    (hs : ∀ j, j ≠ i → eval x (Cyclic.L (a j)) ≠ 0)
    (ht : Cyclic.tri (a ((σ n).symm i)) (a i) (a (σ n i)) ≠ 0) :
    eval x (Cyclic.Nh (σ n) a 0) ≠ 0 := by
  rw [Cyclic.restriction (σ n) a 0 i (Cyclic.rotate_ne n) (eval x) hi,eval_C]
  refine mul_ne_zero (Cyclic.lineCoeff_ne _ _ _ ht) (prod_ne_zero_iff.mpr ?_)
  intro j hj
  exact hs _ (mem_erase.mp (mem_erase.mp (mem_erase.mp hj).2).2).1

theorem at_pole (i : Index n) (hi : eval x (Cyclic.L (a i)) = 0)
    (s : Fin 3) :
    eval x (Fh a s) = - eval x (Cyclic.Nh (σ n) a 0) *
      (eval x (pderiv s (Cyclic.L (a i))) * ∏ j ∈ univ.erase i, eval x (Cyclic.L (a j))) := by
  have hd : Cyclic.Dh a = Cyclic.L (a i) * ∏ j ∈ univ.erase i, Cyclic.L (a j) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [Fh,Cyclic.Fh,hd,pderiv_mul]
  simp only [map_mul,map_sub,map_add,map_prod,hi]
  ring

theorem poles_iff (g : General a) :
    (eval x (Cyclic.Dh a) = 0 ∧ eval x (Fh a 0) = 0 ∧ eval x (Fh a 1) = 0) ↔
    ∃ i j, i ≠ j ∧ eval x (Cyclic.L (a i)) = 0 ∧ eval x (Cyclic.L (a j)) = 0 := by
  rw [Cyclic.Dh,map_prod,prod_eq_zero_iff]
  constructor
  · rintro ⟨⟨i,_,hi⟩,h₀,h₁⟩
    by_contra h
    have hs (j) (hj : j ≠ i) : eval x (Cyclic.L (a j)) ≠ 0 :=
      fun e => h ⟨i,j,hj.symm,hi,e⟩
    have hu := single_pole a x i hi hs (triple_ne a g i)
    have hp : (∏ j ∈ univ.erase i, eval x (Cyclic.L (a j))) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun j hj => hs _ (mem_erase.mp hj).1)
    rcases row_nonzero a g i with h' | h'
    · rw [at_pole a x i hi] at h₀
      exact (mul_ne_zero (neg_ne_zero.mpr hu) (mul_ne_zero
        (by simpa [Cyclic.L,pderiv_X] using h') hp)) h₀
    · rw [at_pole a x i hi] at h₁
      exact (mul_ne_zero (neg_ne_zero.mpr hu) (mul_ne_zero
        (by simpa [Cyclic.L,pderiv_X] using h') hp)) h₁
  · rintro ⟨i,j,hij,hi,hj⟩
    have hp : (∏ j ∈ univ.erase i, eval x (Cyclic.L (a j))) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hij.symm,mem_univ j⟩) hj
    refine ⟨⟨i,mem_univ _,hi⟩,?_⟩
    simp only [at_pole a x i hi,hp,mul_zero,and_self]

omit [CharZero k] in
theorem infinity_two (g : General a) (hz : x 2 = 0) (i j : Index n) (hij : i ≠ j)
    (hi : eval x (Cyclic.L (a i)) = 0) (hj : eval x (Cyclic.L (a j)) = 0) : x = 0 := by
  simp [Cyclic.L,hz] at hi hj
  have h := g.pair i j hij
  funext r
  fin_cases r
  · change x 0 = 0
    apply (mul_eq_zero.mp (show Cyclic.det (a i) (a j) * x 0 = 0 from ?_)).resolve_left h
    unfold Cyclic.det
    linear_combination (a i).2 * hj - (a j).2 * hi
  · change x 1 = 0
    apply (mul_eq_zero.mp (show Cyclic.det (a i) (a j) * x 1 = 0 from ?_)).resolve_left h
    unfold Cyclic.det
    linear_combination (a j).1 * hi - (a i).1 * hj
  · exact hz

theorem euler :
    X 0 * Fh a 0 + X 1 * Fh a 1 + X 2 * Fh a 2 =
      -3 * Cyclic.Nh (σ n) a 0 * Cyclic.Dh a := by
  have h₁ := (Cyclic.homogeneous_Nh (σ n) a 0).sum_X_mul_pderiv
  have h₂ := (Cyclic.homogeneous_Dh a).sum_X_mul_pderiv
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at h₁ h₂
  simp only [Index, Fintype.card_fin, Nat.add_sub_cancel,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at h₁ h₂
  let N := Cyclic.Nh (σ n) a 0
  let D := Cyclic.Dh a
  change X 0 * pderiv 0 N + (X 1 * pderiv 1 N + X 2 * pderiv 2 N) = _ at h₁
  change X 0 * pderiv 0 D + (X 1 * pderiv 1 D + X 2 * pderiv 2 D) = _ at h₂
  dsimp only [N,D] at h₁ h₂
  unfold Fh Cyclic.Fh
  linear_combination Cyclic.Dh a * h₁ - Cyclic.Nh (σ n) a 0 * h₂

end RoundTwo.Boundary

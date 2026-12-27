import Point.Field

/-! Rational affine lines, with the parameter recovered from a nonconstant coordinate. -/
noncomputable section
namespace Strengthening
open RoundFour PolarVolumes.Area IntermediateField

def onLine (a u : Fin 2 → ℚ) (t : ℝ) : Plane :=
  fun i => (a i : ℝ) + t * (u i : ℝ)

theorem onLine_field (a u : Fin 2 → ℚ) (hu : u ≠ 0) (t : ℝ) :
    jointField (onLine a u t) = ℚ⟮t⟯ := by
  apply le_antisymm
  · apply jointField_le.mpr
    intro j
    exact ℚ⟮t⟯.add_mem (ℚ⟮t⟯.algebraMap_mem (a j))
      (ℚ⟮t⟯.mul_mem (mem_adjoin_simple_self ℚ t) (ℚ⟮t⟯.algebraMap_mem (u j)))
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
    have hn : (u j : ℝ) ≠ 0 := by exact_mod_cast (show u j ≠ 0 from hj)
    let K := jointField (onLine a u t)
    have hr (q : ℚ) : (q : ℝ) ∈ K := K.algebraMap_mem q
    have h := K.div_mem (K.sub_mem (coord_mem_jointField (onLine a u t) j) (hr (a j))) (hr (u j))
    apply adjoin_simple_le_iff.mpr
    change (((a j : ℝ) + t * (u j : ℝ)) - (a j : ℝ)) / (u j : ℝ) ∈ K at h
    rwa [add_sub_cancel_left,mul_div_cancel_right₀ _ hn] at h

theorem affine_param (x y : ℝ) (a b c : ℚ)
    (hn : b ≠ 0 ∨ c ≠ 0) (hl : (a : ℝ) + (b : ℝ)*x + (c : ℝ)*y = 0) :
    ∃ (p u : Fin 2 → ℚ) (t : ℝ), u ≠ 0 ∧ onLine p u t = ![x,y] ∧
      jointField ![x,y] = ℚ⟮t⟯ := by
  suffices h : ∃ (p u : Fin 2 → ℚ) (t : ℝ), u ≠ 0 ∧ onLine p u t = ![x,y] by
    obtain ⟨p,u,t,hu,e⟩ := h
    exact ⟨p,u,t,hu,e, by rw [← e,onLine_field p u hu]⟩
  rcases hn with h | h
  · have hb : (b : ℝ) ≠ 0 := by exact_mod_cast h
    refine ⟨![-a/b,0], ![-c/b,1], y, fun he => one_ne_zero (congrFun he 1), ?_⟩
    funext i
    fin_cases i
    · simp [onLine]
      field_simp
      linarith
    · simp [onLine]
  · have hc : (c : ℝ) ≠ 0 := by exact_mod_cast h
    refine ⟨![0,-a/c], ![1,-b/c], x, fun he => one_ne_zero (congrFun he 0), ?_⟩
    funext i
    fin_cases i
    · simp [onLine]
    · simp [onLine]
      field_simp
      linarith

end Strengthening

namespace Strengthening.Line
open RoundFour RoundTwo PolarVolumes.Area PolarVolumes.Incidence Polynomial
variable {n : ℕ} (P : CData n) (a u : Fin 2 → ℚ)

abbrev Bi := MvPolynomial (Fin 2) ℚ

def res : Bi →+* ℚ[X] :=
  MvPolynomial.eval₂Hom C fun j => C (a j) + X * C (u j)

@[simp] theorem res_X (j : Fin 2) :
    res a u (MvPolynomial.X j) = C (a j) + X * C (u j) := by simp [res]

@[simp] theorem res_C (q : ℚ) : res a u (MvPolynomial.C q) = C q := by simp [res]

theorem eval_res (t : ℝ) (p : Bi) :
    aeval t (res a u p) = evalAt (xy (onLine a u t)) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simp [evalAt, Clearing.atPair]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,hp,evalAt_coord,res_X]
    simp [onLine]
    exact Or.inl (mul_comm _ _)

theorem degree_res (p : Bi) : (res a u p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  rw [res, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hd))
  apply Finset.sum_le_sum
  intro i _
  have hi : (C (a i) + X * C (u i)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left _ hi).trans (le_of_eq (mul_one _))

theorem res_chain (p : Bi) :
    derivative (res a u p) =
      C (u 0) * res a u (MvPolynomial.pderiv 0 p) +
      C (u 1) * res a u (MvPolynomial.pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X p j hp =>
    rw [map_mul,derivative_mul,hp]
    fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

abbrev num : ℚ[X] := res a u (Cyclic.N P.σ P.a P.apex)
abbrev den : ℚ[X] := res a u (Cyclic.D P.a)
abbrev grad (j : Fin 2) : ℚ[X] := res a u (Cyclic.F P.σ P.a P.apex j)
abbrev slack (i : Fin n) : ℚ[X] := res a u (Cyclic.l (P.a i))

def H : ℚ[X] := C (u 0) * grad P a u 0 + C (u 1) * grad P a u 1

theorem directional : H P a u =
    den P a u * derivative (num P a u) - num P a u * derivative (den P a u) := by
  simp only [H,grad,Cyclic.F,den,num,res_chain,map_sub,map_mul]
  ring

theorem degree_num : (num P a u).natDegree ≤ n-3 :=
  (degree_res a u _).trans (by simpa using Cyclic.degree_N P.σ P.a P.apex)

theorem degree_grad (j : Fin 2) : (grad P a u j).natDegree ≤ 2*n-4 :=
  (degree_res a u _).trans (by simpa using Cyclic.degree_F P.σ P.a P.apex j (by simpa using P.hn))

end Strengthening.Line

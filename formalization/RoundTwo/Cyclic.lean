import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Universal cyclic numerator

A fan with apex `o` gives the padded numerator without division by a
polynomial. The proof telescopes along a fixed-point-free permutation.
Only the restriction theorem needs the two neighbours to differ.
Variables 0, 1, 2 are X, Y, Z respectively.
-/

noncomputable section
namespace RoundTwo.Cyclic

open MvPolynomial Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι)

def det (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

def tri (u v w : R × R) : R := det v w + det u v - det u w

def L (v : R × R) : MvPolynomial (Fin 3) R :=
  X 2 - (C v.1 * X 0 + C v.2 * X 1)

def l (v : R × R) : MvPolynomial (Fin 2) R :=
  1 - (C v.1 * X 0 + C v.2 * X 1)

def Dh := ∏ i, L (a i)

def D := ∏ i, l (a i)

def omitPair (i j : ι) := (univ.erase i).erase j

def triangleTerm (i j : ι) :=
  C (tri (a o) (a i) (a j)) * ∏ k ∈ (omitPair i j).erase o, L (a k)

variable [Algebra ℚ R]

def half (R : Type*) [CommRing R] [Algebra ℚ R] : R :=
  algebraMap ℚ R (1 / 2)

def Nh := C (half R) * ∑ i, triangleTerm a o i (σ i)

def Zchart : MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C ![X 0, X 1, 1]

def N := Zchart (Nh σ a o)

def Fh (j : Fin 3) := Dh a * pderiv j (Nh σ a o) - Nh σ a o * pderiv j (Dh a)

def F (j : Fin 2) := D a * pderiv j (N σ a o) - N σ a o * pderiv j (D a)

theorem two_half : 2 * half R = 1 := by
  have e := congrArg (algebraMap ℚ R) (show (2 : ℚ) * (1 / 2) = 1 by norm_num)
  simpa only [half, map_mul, map_ofNat, map_one] using e

theorem two_C_half {τ : Type*} : 2 * (C (half R) : MvPolynomial τ R) = 1 := by
  rw [← map_ofNat C 2, ← map_mul, two_half, map_one]

theorem twice_Nh : 2 * Nh σ a o = ∑ i, triangleTerm a o i (σ i) := by
  rw [Nh, ← mul_assoc, two_C_half, one_mul]

def edgeTerm (i j : ι) :=
  C (det (a i) (a j)) * ∏ k ∈ omitPair i j, L (a k)

omit [Algebra ℚ R] in
theorem triangle_linear (u v w : R × R) :
    X 2 * C (tri u v w) = C (det v w) * L u + C (det u v) * L w -
      C (det u w) * L v := by
  simp only [tri, det, L, map_add, map_sub, map_mul]
  ring

omit [Algebra ℚ R] in
private theorem extract_factor (i j k : ι) (hi : k ≠ i) (hj : k ≠ j) :
    (∏ r ∈ omitPair i j, L (a r)) =
      L (a k) * ∏ r ∈ (omitPair i j).erase k, L (a r) :=
  (mul_prod_erase _ _ (by simp [omitPair, hi, hj])).symm

omit [Algebra ℚ R] in
theorem triangle_edge (i j : ι) (hij : i ≠ j) :
    X 2 * triangleTerm a o i j = edgeTerm a i j + edgeTerm a o i - edgeTerm a o j := by
  by_cases hi : o = i
  · subst o
    have hz : det (a i) (a i) = 0 := by unfold det; ring
    simp [triangleTerm, edgeTerm, tri, hz]
  by_cases hj : o = j
  · subst o
    have h : omitPair j i = omitPair i j := erase_right_comm
    have hd : det (a j) (a i) = -det (a i) (a j) := by unfold det; ring
    have hz : det (a j) (a j) = 0 := by unfold det; ring
    simp [triangleTerm, edgeTerm, tri, h, hd, hz]
  have h₁ : (omitPair o i).erase j = (omitPair i j).erase o := by
    ext
    simp only [omitPair, mem_erase, and_left_comm]
  have h₂ : (omitPair o j).erase i = (omitPair i j).erase o := by
    ext
    simp only [omitPair, mem_erase, and_left_comm]
  unfold triangleTerm edgeTerm
  rw [← mul_assoc, triangle_linear,
    extract_factor a i j o hi hj, extract_factor a o i j (Ne.symm hj) hij.symm,
    extract_factor a o j i (Ne.symm hi) hij, h₁, h₂]
  ring

theorem cyclic_hom (hσ : ∀ i, σ i ≠ i) :
    2 * X 2 * Nh σ a o =
      ∑ i, C (det (a i) (a (σ i))) * ∏ j ∈ (univ.erase i).erase (σ i), L (a j) := by
  rw [mul_comm 2, mul_assoc, twice_Nh, mul_sum]
  simp_rw [fun i => triangle_edge a o i (σ i) (hσ i).symm,
    sum_sub_distrib, sum_add_distrib]
  rw [Equiv.sum_comp σ (edgeTerm a o), add_sub_cancel_right]
  rfl

omit [Algebra ℚ R] in
theorem Zchart_L (v : R × R) : Zchart (L v) = l v := by
  simp only [L, l, map_sub, map_add, map_mul]
  simp [Zchart]

omit [Algebra ℚ R] [DecidableEq ι] in
theorem Zchart_Dh : Zchart (Dh a) = D a := by
  simp only [Dh, D, map_prod, Zchart_L]

theorem cyclic_aff (hσ : ∀ i, σ i ≠ i) :
    2 * N σ a o = ∑ i, C (det (a i) (a (σ i))) *
      ∏ j ∈ (univ.erase i).erase (σ i), l (a j) := by
  have h := congrArg Zchart (cyclic_hom σ a o hσ)
  have hz : Zchart (X 2 : MvPolynomial (Fin 3) R) = 1 := by simp [Zchart]
  have hc (x : R) : Zchart (C x) = C x := by simp [Zchart]
  simpa only [N, map_sum, map_prod, map_mul, map_ofNat, hz, hc, mul_one, Zchart_L] using h

end RoundTwo.Cyclic

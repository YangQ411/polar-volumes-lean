import RoundTwo.RankForms
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

/-! # The homogeneous quotient of a pair of relatively prime ternary forms

The quotient here is a quotient of a vector space in a fixed degree.
Relative primality means that every common divisor is a unit.
-/

open MvPolynomial

noncomputable section

namespace RoundTwo.Rank

variable {K : Type*} [Field K]

/-- The subspace of the degree-`k` forms that are multiples of `G`
by forms of degree `k-d`. We use this with `G` of degree `d ≤ k`. -/
def multiples (G : MvPolynomial (Fin 3) K) (d k : ℕ) : Submodule K (S K k) where
  carrier := {x | ∃ y : S K (k-d), G * y.val = x.val}
  zero_mem' := ⟨0, mul_zero G⟩
  add_mem' := by
    rintro x z ⟨y, hy⟩ ⟨w, hw⟩
    refine ⟨y+w, ?_⟩
    change G * (y.val + w.val) = x.val + z.val
    rw [mul_add, hy, hw]
  smul_mem' := by
    rintro a x ⟨y, hy⟩
    refine ⟨a • y, ?_⟩
    change G * (a • y.val) = a • x.val
    rw [mul_smul_comm, hy]

/-- Sum of the two spaces of multiples, in degree `k`. -/
abbrev relations (G H : MvPolynomial (Fin 3) K) (d k : ℕ) :=
  multiples G d k ⊔ multiples H d k

/-- Quotient of the vector space of degree-`k` forms by the relations. -/
abbrev Q (G H : MvPolynomial (Fin 3) K) (d k : ℕ) := S K k ⧸ relations G H d k

variable {d k : ℕ} {G H : MvPolynomial (Fin 3) K}

theorem mem_multiples {x : S K k} :
    x ∈ multiples G d k ↔ ∃ y : S K (k-d), G * y.val = x.val := Iff.rfl

/-- Graded multiplication by `G`. -/
def mulMap (hG : G.IsHomogeneous d) (hk : d ≤ k) : S K (k-d) →ₗ[K] S K k where
  toFun y := ⟨G * y.val, by
    have hy : y.val.IsHomogeneous (k-d) := y.property
    rw [mem_homogeneousSubmodule]
    simpa only [Nat.add_sub_of_le hk] using hG.mul hy⟩
  map_add' y w := Subtype.ext (mul_add G y.val w.val)
  map_smul' a y := Subtype.ext (mul_smul_comm a G y.val)

theorem mulMap_injective (hG : G.IsHomogeneous d) (hG0 : G ≠ 0) (hk : d ≤ k) :
    Function.Injective (mulMap hG hk) := by
  intro y w h
  exact Subtype.ext (mul_left_cancel₀ hG0 (congrArg Subtype.val h))

theorem range_mulMap (hG : G.IsHomogeneous d) (hk : d ≤ k) :
    LinearMap.range (mulMap hG hk) = multiples G d k := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem finrank_multiples (hG : G.IsHomogeneous d) (hG0 : G ≠ 0) (hk : d ≤ k) :
    Module.finrank K (multiples G d k) = (k-d+2).choose 2 := by
  rw [← range_mulMap hG hk, LinearMap.finrank_range_of_inj (mulMap_injective hG hG0 hk),
    finrank_S]

/-- Divisibility in the whole ring suffices to produce a witness with
the required grading. -/
theorem mem_multiples_iff_dvd (hG : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (hk : d ≤ k) {x : S K k} : x ∈ multiples G d k ↔ G ∣ x.val := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.val, hy.symm⟩
  · rintro ⟨y, hy⟩
    have h : (G * y).IsHomogeneous k := hy ▸ x.property
    exact ⟨⟨y, cofactor_homogeneous hG hG0 h hk⟩, hy.symm⟩

/-- Product divisibility uses the decomposition monoid of polynomials
over a field. It does not require a Bézout identity. -/
theorem multiples_inf (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hcop : IsRelPrime G H) (hk : 2*d ≤ k) :
    multiples G d k ⊓ multiples H d k = multiples (G*H) (2*d) k := by
  have hd : d ≤ k := by omega
  have hGH : (G*H).IsHomogeneous (2*d) := by rw [two_mul]; exact hG.mul hH
  ext x
  rw [Submodule.mem_inf, mem_multiples_iff_dvd hG hG0 hd,
    mem_multiples_iff_dvd hH hH0 hd, mem_multiples_iff_dvd hGH (mul_ne_zero hG0 hH0) hk]
  exact ⟨fun h => hcop.mul_dvd h.1 h.2,
    fun h => ⟨dvd_trans (dvd_mul_right G H) h, dvd_trans (dvd_mul_left H G) h⟩⟩

theorem twice_choose (t : ℕ) : 2 * (t+2).choose 2 = (t+1) * (t+2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (t+2) 2
  rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_one,
    show t + 2 - 1 = t + 1 by omega] at h
  exact h.symm

/-- The second difference of the homogeneous dimension polynomial.
Using an additive identity avoids any subtraction of dimensions. -/
theorem choose_identity (hk : 2*d ≤ k) :
    (k+2).choose 2 + (k-2*d+2).choose 2 =
      (k-d+2).choose 2 + (k-d+2).choose 2 + d^2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_add, mul_add, mul_add, twice_choose, twice_choose, twice_choose]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2*d+t-d = d+t by omega, Nat.add_sub_cancel_left]
  ring

/-- Exact homogeneous quotient rank. In particular this includes `k = 2*d`. -/
theorem finrank_Q (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hG0 : G ≠ 0) (hH0 : H ≠ 0) (hcop : IsRelPrime G H)
    (_hd : 0 < d) (hk : 2*d ≤ k) :
    Module.finrank K (Q G H d k) = d^2 := by
  have hd : d ≤ k := by omega
  have hGH : (G*H).IsHomogeneous (2*d) := by rw [two_mul]; exact hG.mul hH
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (multiples G d k) (multiples H d k)
  rw [multiples_inf hG hH hG0 hH0 hcop hk, finrank_multiples hGH (mul_ne_zero hG0 hH0) hk,
    finrank_multiples hG hG0 hd, finrank_multiples hH hH0 hd] at hs
  have hq := Submodule.finrank_quotient_add_finrank (relations G H d k)
  rw [finrank_S] at hq
  have hc := choose_identity hk
  unfold Q relations at *
  omega

end RoundTwo.Rank

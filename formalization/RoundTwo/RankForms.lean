import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Ternary forms over an arbitrary field

The degree index is a homogeneous grading. In particular the zero polynomial
is a member of each of the homogeneous submodules.
-/

open MvPolynomial

noncomputable section

namespace RoundTwo.Rank

variable (K : Type*) [Field K]

/-- The vector space of homogeneous ternary forms of degree `t`. -/
abbrev S (t : ℕ) := ↥(homogeneousSubmodule (Fin 3) K t)

instance finite_S (t : ℕ) : FiniteDimensional K (S K t) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) K t)

/-- Exponents of the degree-`t` monomials. -/
def exponents (t : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag t

theorem mem_exponents (t : ℕ) (a : Fin 3 →₀ ℕ) :
    a ∈ exponents t ↔ a.degree = t := by
  simp [exponents, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem card_exponents (t : ℕ) : (exponents t).card = (t + 2).choose 2 := by
  rw [exponents, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin, show 3 + t - 1 = t + 2 by omega, Nat.choose_symm_add]

theorem support_description (t : ℕ) :
    homogeneousSubmodule (Fin 3) K t = restrictSupport K ↑(exponents t) := by
  rw [homogeneousSubmodule_eq_finsupp_supported, restrictSupport]
  have h : (↑(exponents t) : Set (Fin 3 →₀ ℕ)) = {a | a.degree = t} := by
    ext a
    exact mem_exponents t a
  rw [h]

/-- Transport the supported monomial basis to the homogeneous submodule. -/
def monomialBasis (t : ℕ) : Module.Basis (exponents t) K (S K t) := by
  let b := basisRestrictSupport (σ := Fin 3) K (↑(exponents t) : Set (Fin 3 →₀ ℕ))
  exact b.map (LinearEquiv.ofEq _ _ (support_description K t).symm)

theorem monomialBasis_apply (t : ℕ) (a : exponents t) :
    (monomialBasis K t a).val = monomial a.val 1 := by
  let s : Set (Fin 3 →₀ ℕ) := ↑(exponents t)
  exact congrArg (AddMonoidAlgebra.ofCoeff (R := K) (M := Fin 3 →₀ ℕ))
    (Finsupp.supportedEquivFinsupp_symm_single (R := K) s a (1 : K))

theorem finrank_S (t : ℕ) : Module.finrank K (S K t) = (t + 2).choose 2 := by
  rw [Module.finrank_eq_card_basis (monomialBasis K t), Fintype.card_coe, card_exponents]

variable {K} {d t k : ℕ} {G H : MvPolynomial (Fin 3) K}

/-- A homogeneous multiplier shifts the homogeneous component projections. -/
theorem component_mul (hG : G.IsHomogeneous d) (H : MvPolynomial (Fin 3) K) (t : ℕ) :
    homogeneousComponent (d+t) (G * H) = G * homogeneousComponent t H := by
  conv_lhs => rw [← sum_homogeneousComponent H, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single t]
  · exact homogeneousComponent_eq_self (hG.mul (homogeneousComponent_isHomogeneous _ _))
  · intro i _ hi
    have h := hG.mul (homogeneousComponent_isHomogeneous i H)
    rw [homogeneousComponent_of_mem h, ite_eq_right (by omega)]
  · intro ht
    rw [Finset.mem_range] at ht
    rw [homogeneousComponent_eq_zero t H (by omega), mul_zero, map_zero]

/-- Homogeneity of the cofactor, including when the product is zero. -/
theorem cofactor_homogeneous (hG : G.IsHomogeneous d) (hG0 : G ≠ 0)
    (h : (G * H).IsHomogeneous k) (hk : d ≤ k) : H.IsHomogeneous (k-d) := by
  have e := component_mul hG H (k-d)
  rw [Nat.add_sub_of_le hk, homogeneousComponent_eq_self h] at e
  exact (mul_left_cancel₀ hG0 e).symm ▸ homogeneousComponent_isHomogeneous _ _

/-- Restrict substitution by linear forms to each graded piece. -/
def substitution {f : Fin 3 → MvPolynomial (Fin 3) K}
    (hf : ∀ i, (f i).IsHomogeneous 1) (t : ℕ) : S K t →ₗ[K] S K t :=
  ((aeval f).toLinearMap.domRestrict (homogeneousSubmodule (Fin 3) K t)).codRestrict
    (homogeneousSubmodule (Fin 3) K t) fun p => by
      have hp : p.val.IsHomogeneous t := p.property
      change (aeval f p.val).IsHomogeneous t
      simpa only [one_mul] using hp.aeval f hf

end RoundTwo.Rank

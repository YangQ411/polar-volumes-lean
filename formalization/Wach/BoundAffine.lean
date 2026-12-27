import Mathlib.Tactic.FinCases
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.LinearCombination

-- Extracted from RoundTwo.RankForms
/-! # Ternary forms over an arbitrary field

The degree index is a homogeneous grading. In particular the zero polynomial
is a member of each of the homogeneous submodules.
-/

open MvPolynomial

noncomputable section

namespace Wach.Bound.Rank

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

end Wach.Bound.Rank
end

-- Extracted from RoundTwo.Rank
/-! # The homogeneous quotient of a pair of relatively prime ternary forms

The quotient here is a quotient of a vector space in a fixed degree.
Relative primality means that every common divisor is a unit.
-/

open MvPolynomial

noncomputable section

namespace Wach.Bound.Rank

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

end Wach.Bound.Rank
end

-- Extracted from RoundTwo.Cyclic
noncomputable section
namespace Wach.Bound.Cyclic
open MvPolynomial Finset
variable {R : Type*} [CommRing R]
def Zchart : MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C ![X 0, X 1, 1]


-- Extracted from RoundTwo.CyclicDegree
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


end Wach.Bound.Cyclic
end

-- Extracted from RoundTwo.AffineChart
/-! # Ternary forms and their two binary specializations -/

noncomputable section
namespace Wach.Bound.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d : ℕ}
local notation "T" => MvPolynomial (Fin 3) K
local notation "B" => MvPolynomial (Fin 2) K

/-- Restriction to the line Z=0. -/
def leading : T →+* B := eval₂Hom C ![X 0,X 1,0]

def includeXY : B →+* T := eval₂Hom C ![X 0,X 1]

theorem retract (q : B) : leading (includeXY q) = q ∧ Zchart (includeXY q) = q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [leading,includeXY,Zchart]
  | add p q hp hq => simp only [map_add,hp.1,hp.2,hq.1,hq.2,and_self]
  | mul_X p i hp =>
    simp only [map_mul,hp.1,hp.2]
    fin_cases i <;> simp [leading,includeXY,Zchart]

theorem leading_hom {p : T} (hp : p.IsHomogeneous d) : (leading p).IsHomogeneous d := by
  have h (i : Fin 3) : (![X 0,X 1,0] i : B).IsHomogeneous 1 := by
    fin_cases i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  simpa only [one_mul] using! hp.eval₂ C ![X 0,X 1,0] (fun r => isHomogeneous_C _ r) h

theorem include_hom {q : B} (hq : q.IsHomogeneous d) : (includeXY q).IsHomogeneous d := by
  have h (i : Fin 2) : (![X 0,X 1] i : T).IsHomogeneous 1 := by
    fin_cases i <;> exact isHomogeneous_X _ _
  simpa only [one_mul] using! hq.eval₂ C ![X 0,X 1] (fun r => isHomogeneous_C _ r) h

theorem sub_restrict (p : T) : X 2 ∣ p - includeXY (leading p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [includeXY,leading]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hi : X 2 ∣ (X i : T) - includeXY (leading (X i)) := by
      fin_cases i <;> simp [leading,includeXY]
    rw [map_mul,map_mul,show p * X i - includeXY (leading p) * includeXY (leading (X i)) =
      p * (X i - includeXY (leading (X i))) + (p - includeXY (leading p)) * includeXY (leading (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_left hp _)

theorem ker_leading {p : T} : leading p = 0 ↔ X 2 ∣ p := by
  constructor
  · intro h
    simpa only [h,map_zero,sub_zero] using sub_restrict p
  · rintro ⟨q,rfl⟩
    simp [leading]

theorem split {p : T} (hp : p.IsHomogeneous (d+1)) :
    ∃ q : T, q.IsHomogeneous d ∧ p = includeXY (leading p) + X 2 * q := by
  obtain ⟨q,hq⟩ := sub_restrict p
  have h : (X 2 * q).IsHomogeneous (d+1) := by
    rw [← hq]
    exact hp.sub (include_hom (leading_hom hp))
  exact ⟨q,by simpa using cofactor_homogeneous (isHomogeneous_X _ _) (X_ne_zero _) h (by omega),
    (sub_eq_iff_eq_add'.mp hq)⟩

theorem exact_degree {p : T} (hp : p.IsHomogeneous d) (hz : leading p ≠ 0) :
    (Zchart p).totalDegree = d := by
  cases d with
  | zero => exact Nat.eq_zero_of_le_zero (degree_Zchart hp)
  | succ d =>
    obtain ⟨q,hq,he⟩ := split hp
    have hx : Zchart (X 2 : T) = 1 := by simp [Zchart]
    have h' := congrArg (Zchart (R := K)) he
    rw [map_add,map_mul,hx,one_mul,(retract _).2] at h'
    rw [h',totalDegree_add_eq_left_of_totalDegree_lt,(leading_hom hp).totalDegree hz]
    rw [(leading_hom hp).totalDegree hz]
    exact Nat.lt_succ_of_le (degree_Zchart hq)

theorem injective_zero {p : T} (hp : p.IsHomogeneous d) (he : Zchart p = 0) : p = 0 := by
  induction d generalizing p with
  | zero =>
    have hc := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hp)
    rw [hc] at he ⊢
    simpa [Zchart] using he
  | succ d ih =>
    have h0 : leading p = 0 := by
      by_contra hn
      have := exact_degree hp hn
      simp [he] at this
    obtain ⟨q,hq,eq⟩ := split hp
    rw [h0,map_zero,zero_add] at eq
    rw [eq,map_mul,show Zchart (X 2 : T) = 1 by simp [Zchart],one_mul] at he
    rw [eq,ih hq he,mul_zero]

theorem pad {k : ℕ} {p : T} (hp : p.IsHomogeneous d) (hk : d ≤ k) :
    (X 2 ^ (k-d) * p).IsHomogeneous k ∧ Zchart (X 2 ^ (k-d) * p) = Zchart p := by
  constructor
  · simpa only [Nat.sub_add_cancel hk] using (isHomogeneous_X_pow 2 (k-d)).mul hp
  · simp [Zchart]

theorem lift_binary (q : B) : ∃ (k : ℕ) (p : T), p.IsHomogeneous k ∧ Zchart p = q := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp [Zchart]⟩
  | add p q hp hq =>
    obtain ⟨i,f,hf,rfl⟩ := hp
    obtain ⟨j,g,hg,rfl⟩ := hq
    obtain ⟨hf',ef⟩ := pad hf (le_max_left i j)
    obtain ⟨hg',eg⟩ := pad hg (le_max_right i j)
    exact ⟨_,_,hf'.add hg',by rw [map_add,ef,eg]⟩
  | mul_X p i hp =>
    obtain ⟨k,f,hf,rfl⟩ := hp
    exact ⟨_,_,hf.mul (include_hom (isHomogeneous_X _ i)),by rw [map_mul,(retract _).2]⟩

end Wach.Bound.Affine
end

-- Extracted from RoundTwo.AffineLeading
/-! # No common projective zero at infinity implies relative primality -/

noncomputable section
namespace Wach.Bound.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d : ℕ}
local notation "T" => MvPolynomial (Fin 3) K
local notation "B" => MvPolynomial (Fin 2) K
variable {G H : MvPolynomial (Fin 3) K}

theorem leading_eval {A : Type} [CommRing A] [Algebra K A] (x : Fin 2 → A) (p : T) :
    aeval x (leading p) = aeval ![x 0,x 1,0] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [leading]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    fin_cases i <;> simp [leading]

theorem leading_powers
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0)
    (i : Fin 2) : ∃ r : ℕ, X i ^ r ∈ Ideal.span ({leading G,leading H} : Set (MvPolynomial (Fin 2) K)) := by
  change X i ∈ (Ideal.span ({leading G,leading H} : Set (MvPolynomial (Fin 2) K))).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro x hx
  have hg := hx (leading G) (Ideal.subset_span (by simp))
  have hh := hx (leading H) (Ideal.subset_span (by simp))
  rw [leading_eval] at hg hh
  have h0 := no ![x 0,x 1,0] rfl hg hh
  rw [aeval_X]
  fin_cases i
  · exact congrFun h0 0
  · exact congrFun h0 1

theorem leading_coprime
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    IsRelPrime (leading G) (leading H) := by
  obtain ⟨r,hr⟩ := leading_powers no 0
  obtain ⟨s,hs⟩ := leading_powers no 1
  have pp : IsRelPrime (X 0 : B) (X 1) := by
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨p,hp⟩
    have h := congrArg (eval ![(0:K),1]) hp
    simp at h
  have hp : IsRelPrime ((X 0 : B)^r) (X 1 ^ s) := pp.pow
  intro q hg hh
  have le : Ideal.span ({leading G,leading H} : Set (MvPolynomial (Fin 2) K)) ≤ Ideal.span {q} := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · exact Ideal.mem_span_singleton.mpr hg
    · rw [Set.mem_singleton_iff.mp h]
      exact Ideal.mem_span_singleton.mpr hh
  exact hp (Ideal.mem_span_singleton.mp (le hr)) (Ideal.mem_span_singleton.mp (le hs))

theorem first_ne (hd : 0 < d) (hh : H.IsHomogeneous d) (hc : IsRelPrime (leading G) (leading H)) :
    leading G ≠ 0 := by
  intro he
  have hu := hc (show leading H ∣ leading G from by rw [he]; exact dvd_zero _) (dvd_refl _)
  have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  rw [(leading_hom hh).totalDegree hu.ne_zero] at h0
  omega

theorem leading_degree_le (p : T) : (leading p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  exact (leading_hom (homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem leading_degree_dvd {p : T} (hg : G.IsHomogeneous d) (hn : leading G ≠ 0)
    (hp : p ∣ G) : (leading p).totalDegree = p.totalDegree := by
  obtain ⟨q,rfl⟩ := hp
  have np : p*q ≠ 0 := fun h => hn (by rw [h,map_zero])
  have h := ((leading_hom hg).totalDegree hn).trans (hg.totalDegree np).symm
  rw [map_mul] at hn h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul np) (right_ne_zero_of_mul np)] at h
  have := leading_degree_le p
  have := leading_degree_le q
  omega

theorem ternary_coprime (hg : G.IsHomogeneous d) (hn : leading G ≠ 0)
    (hc : IsRelPrime (leading G) (leading H)) : IsRelPrime G H := by
  intro p hp hq
  have hu := hc (map_dvd leading hp) (map_dvd leading hq)
  have hd := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  rw [leading_degree_dvd hg hn hp] at hd
  rw [totalDegree_eq_zero_iff_eq_C.mp hd]
  rw [totalDegree_eq_zero_iff_eq_C.mp hd] at hu
  simpa [leading] using hu

/-- A scalar extension cannot introduce a point on the line at infinity. -/
theorem no_after_extension {L : Type} [Field L] [Algebra K L]
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0)
    (x : Fin 3 → L) (hz : x 2 = 0) (hg : aeval x G = 0) (hh : aeval x H = 0) : x = 0 := by
  let y := ![x 0, x 1]
  have he : ![y 0,y 1,0] = x := by
    funext i
    fin_cases i <;> simp [y,hz]
  have hf (i) : y i = 0 := by
    obtain ⟨r,hr⟩ := leading_powers no i
    obtain ⟨p,q,h⟩ := Ideal.mem_span_pair.mp hr
    have h' := congrArg (aeval y) h.symm
    rw [map_pow,aeval_X,map_add,map_mul,map_mul,leading_eval,leading_eval,he,hg,hh,mul_zero,
      mul_zero,add_zero] at h'
    exact eq_zero_of_pow_eq_zero h'
  funext i
  fin_cases i
  · exact hf 0
  · exact hf 1
  · exact hz

end Wach.Bound.Affine
end

-- Extracted from RoundTwo.AffineSaturation
/-! # Saturation of a two-form ideal and exactness of homogenization -/

noncomputable section
namespace Wach.Bound.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d k : ℕ}
local notation "T" => MvPolynomial (Fin 3) K
local notation "B" => MvPolynomial (Fin 2) K
variable {G H p : MvPolynomial (Fin 3) K}

/-- Lift a binary syzygy. Correct the multipliers by a Koszul relation, then
divide each one exactly by the last variable in the polynomial ring. -/
theorem cancel_Z (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (h : X 2 * p ∈ Ideal.span ({G,H} : Set (MvPolynomial (Fin 3) K))) : p ∈ Ideal.span ({G,H} : Set (MvPolynomial (Fin 3) K)) := by
  rw [Ideal.mem_span_pair] at h ⊢
  obtain ⟨a,b,he⟩ := h
  have eq := congrArg leading he
  rw [map_add,map_mul,map_mul,map_mul,show leading (X 2 : T) = 0 by simp [leading],zero_mul] at eq
  have hd : leading G ∣ leading b * leading H := by
    rw [eq_neg_of_add_eq_zero_right eq]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  obtain ⟨c,hc'⟩ := hc.dvd_of_dvd_mul_right hd
  obtain ⟨w,hw⟩ := (ker_leading (p := b - includeXY c * G)).mp (by
    rw [map_sub,map_mul,(retract _).1,hc',mul_comm,sub_self])
  obtain ⟨u,hu⟩ := (ker_leading (p := a + includeXY c * H)).mp (by
    rw [map_add,map_mul,(retract _).1]
    apply mul_right_cancel₀ hn
    rw [zero_mul,add_mul,show c * leading H * leading G = leading b * leading H by rw [hc'];ring]
    exact eq)
  refine ⟨u,w,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R := K) (2 : Fin 3))
  rw [← he]
  linear_combination - G * hu - H * hw

theorem cancel_power (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (r : ℕ) (h : X 2 ^ r * p ∈ Ideal.span ({G,H} : Set (MvPolynomial (Fin 3) K))) :
    p ∈ Ideal.span ({G,H} : Set (MvPolynomial (Fin 3) K)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (cancel_Z hc hn h)

theorem homogenize (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (hp : p.IsHomogeneous k) (h : Zchart p ∈ Ideal.span ({Zchart G,Zchart H} : Set (MvPolynomial (Fin 2) K))) :
    p ∈ Ideal.span ({G,H} : Set (MvPolynomial (Fin 3) K)) := by
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp h
  obtain ⟨i,A,hA,rfl⟩ := lift_binary a
  obtain ⟨j,B',hB,rfl⟩ := lift_binary b
  let t := max k (max (i+d) (j+d))
  obtain ⟨h1,e1⟩ := pad (hA.mul hg) (show i+d ≤ t from (le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨h2,e2⟩ := pad (hB.mul hh) (show j+d ≤ t from (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨h3,e3⟩ := pad hp (show k ≤ t from le_max_left _ _)
  have he := injective_zero ((h1.add h2).sub h3) (by
    rw [map_sub,map_add,e1,e2,e3,map_mul,map_mul,eq,sub_self])
  apply cancel_power hc hn (t-k)
  rw [← sub_eq_zero.mp he]
  exact Ideal.mem_span_pair.mpr ⟨X 2 ^ (t-(i+d)) * A, X 2 ^ (t-(j+d)) * B',
    by rw [mul_assoc,mul_assoc _ B' H]⟩

end Wach.Bound.Affine
end

-- Extracted from RoundTwo.AffineRange
/-! # Stable graded pieces exhaust the affine quotient -/

noncomputable section
namespace Wach.Bound.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d k : ℕ}
local notation "T" => MvPolynomial (Fin 3) K
local notation "B" => MvPolynomial (Fin 2) K

abbrev chartIdeal (G H : T) : Ideal B := Ideal.span {Zchart G,Zchart H}

def toAffine (G H : T) (k : ℕ) : S K k →ₗ[K] (B ⧸ chartIdeal G H) where
  toFun x := Ideal.Quotient.mkₐ K _ (Zchart x.val)
  map_add' x y := by simp
  map_smul' a y := by
    change Ideal.Quotient.mkₐ K _ (Zchart (a • y.val)) = a • Ideal.Quotient.mkₐ K _ (Zchart y.val)
    rw [smul_eq_C_mul,map_mul,show Zchart (C a : T) = C a by simp [Zchart],
      ← smul_eq_C_mul,map_smul]

variable {G H : MvPolynomial (Fin 3) K}

theorem toAffine_ker (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0) (hk : d ≤ k) :
    (toAffine G H k).ker = relations G H d k := by
  ext x
  rw [LinearMap.mem_ker]
  change Ideal.Quotient.mk (chartIdeal G H) (Zchart x.val) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (homogenize hg hh hc hn x.property h)
    let y : S K (k-d) := ⟨_,homogeneousComponent_isHomogeneous (k-d) a⟩
    let z : S K (k-d) := ⟨_,homogeneousComponent_isHomogeneous (k-d) b⟩
    refine Submodule.mem_sup.mpr ⟨mulMap hg hk y, ⟨y,rfl⟩,mulMap hh hk z,⟨z,rfl⟩,?_⟩
    have e := congrArg (homogeneousComponent (d+(k-d))) he
    rw [map_add,mul_comm a G,mul_comm b H,component_mul hg,component_mul hh,
      Nat.add_sub_of_le hk,homogeneousComponent_eq_self x.property] at e
    exact Subtype.ext e
  · intro h
    obtain ⟨y,⟨a,ha⟩,z,⟨b,hb⟩,rfl⟩ := Submodule.mem_sup.mp h
    change Zchart (y.val + z.val) ∈ _
    rw [← ha,← hb,map_add,map_mul,map_mul]
    exact Ideal.mem_span_pair.mpr ⟨Zchart a.val,Zchart b.val,by rw [mul_comm _ (Zchart G),mul_comm _ (Zchart H)]⟩

theorem toAffine_rank (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d) (hd : 0 < d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (hg0 : G ≠ 0) (hh0 : H ≠ 0) (hcop : IsRelPrime G H) (hk : 2*d ≤ k) :
    Module.finrank K (LinearMap.range (toAffine G H k)) = d^2 := by
  rw [← (toAffine G H k).quotKerEquivRange.finrank_eq,
    toAffine_ker hg hh hc hn (by omega)]
  exact finrank_Q hg hh hg0 hh0 hcop hd hk

theorem toAffine_mono (G H : T) {s t : ℕ} (hst : s ≤ t) :
    LinearMap.range (toAffine G H s) ≤ LinearMap.range (toAffine G H t) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨h,e⟩ := pad x.property hst
  exact ⟨⟨_,h⟩,congrArg (Ideal.Quotient.mk (chartIdeal G H)) e⟩

theorem toAffine_surjective (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d) (hd : 0 < d)
    (hc : IsRelPrime (leading G) (leading H)) (hn : leading G ≠ 0)
    (hg0 : G ≠ 0) (hh0 : H ≠ 0) (hcop : IsRelPrime G H) (hk : 2*d ≤ k) :
    Function.Surjective (toAffine G H k) := by
  intro x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s,p,hp,rfl⟩ := lift_binary q
  have hm := toAffine_mono G H (le_max_left k s)
  have eq := Submodule.eq_of_le_of_finrank_le hm (by
    rw [toAffine_rank hg hh hd hc hn hg0 hh0 hcop hk,
      toAffine_rank hg hh hd hc hn hg0 hh0 hcop (hk.trans (le_max_left _ _))])
  change Ideal.Quotient.mk (chartIdeal G H) (Zchart p) ∈ LinearMap.range (toAffine G H k)
  rw [eq]
  exact toAffine_mono G H (le_max_right k s) ⟨⟨p,hp⟩,rfl⟩

end Wach.Bound.Affine
end

-- Extracted from RoundTwo.Affine
/-! # Exact affine dimension from absence of points at infinity -/

noncomputable section
namespace Wach.Bound.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d : ℕ} {G H : MvPolynomial (Fin 3) K}

/-- In particular, neither dehomogenized form vanishes or drops degree. -/
theorem degrees (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    (Zchart G).totalDegree = d ∧ (Zchart H).totalDegree = d ∧
    IsRelPrime (leading G) (leading H) ∧ IsRelPrime G H := by
  have hc := leading_coprime no
  have hn := first_ne hd hh hc
  exact ⟨exact_degree hg hn,exact_degree hh (first_ne hd hg hc.symm),hc,ternary_coprime hg hn hc⟩

/-- Every stable graded piece maps bijectively onto the affine quotient. -/
def chartEquiv (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0)
    {k : ℕ} (hk : 2*d ≤ k) :
    Rank.Q G H d k ≃ₗ[K] (MvPolynomial (Fin 2) K ⧸ chartIdeal G H) := by
  have hc := leading_coprime no
  have hn := first_ne hd hh hc
  have hg0 : G ≠ 0 := fun e => hn (by rw [e,map_zero])
  have hh0 : H ≠ 0 := fun e => first_ne hd hg hc.symm (by rw [e,map_zero])
  have hs := toAffine_surjective hg hh hd hc hn hg0 hh0 (ternary_coprime hg hn hc) hk
  have he := (toAffine G H k).quotKerEquivOfSurjective hs
  rw [toAffine_ker hg hh hc hn (by omega)] at he
  exact he

theorem dimension_bounds (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    d^2 ≤ Module.finrank K (MvPolynomial (Fin 2) K ⧸ chartIdeal G H) ∧
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ chartIdeal G H) ≤ d^2 := by
  have hc := leading_coprime no
  have hn := first_ne hd hh hc
  have hg0 : G ≠ 0 := fun e => hn (by rw [e,map_zero])
  have hh0 : H ≠ 0 := fun e => first_ne hd hg hc.symm (by rw [e,map_zero])
  let e := chartEquiv hd hg hh no (le_refl (2*d))
  let _ := Module.Finite.of_surjective e.toLinearMap e.surjective
  have r := finrank_Q hg hh hg0 hh0 (ternary_coprime hg hn hc) hd (le_refl (2*d))
  rw [← r]
  exact ⟨LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) e.injective,
    LinearMap.finrank_le_finrank_of_injective (f := e.symm.toLinearMap) e.symm.injective⟩

theorem dimension (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span {Zchart G,Zchart H}) ∧
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span {Zchart G,Zchart H}) = d^2 := by
  let e := chartEquiv hd hg hh no (le_refl (2*d))
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    le_antisymm (dimension_bounds hd hg hh no).2 (dimension_bounds hd hg hh no).1⟩

end Wach.Bound.Affine
end

import RoundTwo.AffineChart
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # No common projective zero at infinity implies relative primality -/

noncomputable section
namespace RoundTwo.Affine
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

end RoundTwo.Affine

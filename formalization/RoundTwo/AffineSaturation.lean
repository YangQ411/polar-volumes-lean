import RoundTwo.AffineChart
import Mathlib.Tactic.LinearCombination

/-! # Saturation of a two-form ideal and exactness of homogenization -/

noncomputable section
namespace RoundTwo.Affine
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

end RoundTwo.Affine

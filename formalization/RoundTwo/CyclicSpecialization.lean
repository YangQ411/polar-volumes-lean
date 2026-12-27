import RoundTwo.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Algebra.Rat

/-! # Coefficient specialization without nonvanishing assumptions -/

noncomputable section
namespace RoundTwo.Cyclic

open MvPolynomial Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι)

variable {S : Type*} [CommRing S] (φ : R →+* S)

def specialize (i : ι) := (φ (a i).1, φ (a i).2)

omit [DecidableEq ι] in
theorem map_Dh : MvPolynomial.map φ (Dh a) = Dh (specialize a φ) := by
  simp only [Dh, specialize, L, map_prod, map_sub, map_add, map_mul, map_C, map_X]

omit [DecidableEq ι] in
theorem map_D : MvPolynomial.map φ (D a) = D (specialize a φ) := by
  simp only [D, specialize, l, map_prod, map_sub, map_one, map_add, map_mul, map_C, map_X]

theorem map_Zchart (p : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (Zchart p) = Zchart (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [Zchart]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp, map_X]
    fin_cases k <;> simp [Zchart]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem map_Nh : MvPolynomial.map φ (Nh σ a o) = Nh σ (specialize a φ) o := by
  simp only [Nh, specialize, triangleTerm, tri, det, L, half, map_prod, map_sum,
    map_sub, map_add, map_mul, map_C, map_X, RingHom.map_rat_algebraMap]

theorem map_N : MvPolynomial.map φ (N σ a o) = N σ (specialize a φ) o := by
  rw [N, map_Zchart, map_Nh, N]

theorem map_Fh (j : Fin 3) :
    MvPolynomial.map φ (Fh σ a o j) = Fh σ (specialize a φ) o j := by
  simp only [Fh, map_sub, map_mul, ← pderiv_map, map_Dh, map_Nh]

theorem map_F (j : Fin 2) : MvPolynomial.map φ (F σ a o j) = F σ (specialize a φ) o j := by
  simp only [F, map_sub, map_mul, ← pderiv_map, map_D, map_N]

end RoundTwo.Cyclic

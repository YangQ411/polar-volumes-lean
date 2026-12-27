import RoundTwo.Clearing
import Mathlib.Tactic.FinCases

/-! # Equality of the cleared derivatives with the signed area differential -/

noncomputable section
namespace RoundTwo.Clearing

open MvPolynomial PolarVolumes.Incidence PolarVolumes.Fields RoundTwo.Cyclic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι) (x : R × R)

open TrivSqZeroExt

def basisPair (R : Type*) [CommRing R] (j : Fin 2) : R × R :=
  (![1, 0] j, ![0, 1] j)

theorem eval_jet (j : Fin 2) (p : MvPolynomial (Fin 2) R) :
    atPair (liftPair x (basisPair R j)) (MvPolynomial.map (inlHom R R) p) =
      jet (atPair x p) (atPair x (pderiv j p)) := by
  have hX (k : Fin 2) : atPair (liftPair x (basisPair R j))
      (MvPolynomial.map (inlHom R R) (X k)) =
      jet (atPair x (X k)) (atPair x (pderiv j (X k))) := by
    fin_cases j <;> fin_cases k <;> simp [atPair, pderiv_X, liftPair, basisPair, jet]
  induction p using MvPolynomial.induction_on with
  | C c => simp [atPair, jet]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    apply TrivSqZeroExt.ext <;> simp [jet]
  | mul_X p k hp =>
    simp only [map_mul, hp, hX, jet_mul, pderiv_mul, map_add, add_comm]

omit [DecidableEq ι] [Fintype ι] in
theorem unit_lift (v : R × R) (h : ∀ i, IsUnit (1 - paired (a i) x)) (i : ι) :
    IsUnit (1 - paired (liftPair (a i) 0) (liftPair x v)) := by
  rw [isUnit_iff_isUnit_fst]
  simpa [paired, liftPair, jet] using h i

omit [DecidableEq ι] in
theorem fst_twice (v : R × R) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    (twiceArea σ (chart (fun i => liftPair (a i) 0) (liftPair x v))).fst =
      twiceArea σ (chart a x) := by
  unfold twiceArea
  rw [TrivSqZeroExt.fst_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold chart
  rw [chartVelocity _ _ _ (h i), chartVelocity _ _ _ (h (σ i))]
  simp [PolarVolumes.Fields.det, liftPair, jet]

variable [Algebra ℚ R]

theorem derivative_product (j : Fin 2) (hσ : ∀ i, σ i ≠ i)
    (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    2 * atPair x (pderiv j (N σ a o)) =
      atPair x (D a) * differential σ a x (basisPair R j) +
      atPair x (pderiv j (D a)) * twiceArea σ (chart a x) := by
  have hs : (fun i => liftPair (a i) 0) = specialize a (inlHom R R) := by
    funext i
    simp [liftPair, jet, specialize]
  have h₂ := twice_eval_N σ (fun i => liftPair (a i) 0) o (liftPair x (basisPair R j))
    hσ (unit_lift a x _ h)
  rw [show N σ (fun i => liftPair (a i) 0) o =
    MvPolynomial.map (inlHom R R) (N σ a o) by rw [hs, map_N],
    show D (fun i => liftPair (a i) 0) =
    MvPolynomial.map (inlHom R R) (D a) by rw [hs, map_D], eval_jet, eval_jet] at h₂
  have he := congrArg TrivSqZeroExt.snd h₂
  rw [two_mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul, fst_twice σ a x _ h] at he
  simpa [jet, two_mul, differential] using he

theorem twice_eval_F (j : Fin 2) (hσ : ∀ i, σ i ≠ i)
    (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    2 * atPair x (F σ a o j) =
      atPair x (D a) ^ 2 * differential σ a x (basisPair R j) := by
  simp only [F, map_sub, map_mul]
  linear_combination atPair x (D a) * derivative_product σ a o x j hσ h -
    atPair x (pderiv j (D a)) * twice_eval_N σ a o x hσ h

theorem derivative_quotient (j : Fin 2) (hσ : ∀ i, σ i ≠ i)
    (hD : IsUnit (atPair x (D a))) :
    half R * differential σ a x (basisPair R j) =
      Ring.inverse (atPair x (D a) ^ 2) * atPair x (F σ a o j) := by
  rw [eq_comm, Ring.inverse_mul_eq_iff_eq_mul _ _ _ (hD.pow 2), mul_left_comm,
    ← twice_eval_F σ a o x j hσ ((unit_D a x).mp hD), ← mul_assoc,
    mul_comm (half R), two_half, one_mul]

end RoundTwo.Clearing

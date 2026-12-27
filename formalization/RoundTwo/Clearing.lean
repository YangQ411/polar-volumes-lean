import RoundTwo.CyclicSpecialization
import Results.Incidence

/-! # The unit charts and the signed area over general commutative rational algebras -/

noncomputable section
namespace RoundTwo.Clearing

open MvPolynomial PolarVolumes.Incidence PolarVolumes.Fields RoundTwo.Cyclic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι) (x : R × R)

def atPair : MvPolynomial (Fin 2) R →+* R := eval ![x.1, x.2]

theorem atPair_l (v : R × R) : atPair x (l v) = 1 - paired v x := by
  simp [atPair, l, paired]

omit [DecidableEq ι] in
theorem unit_D : IsUnit (atPair x (D a)) ↔ ∀ i, IsUnit (1 - paired (a i) x) := by
  simp only [D, map_prod, IsUnit.prod_univ_iff, atPair_l]

theorem edge_eval (i j : ι) (h : ∀ i, IsUnit (1 - paired (a i) x)) (hne : j ≠ i) :
    atPair x (C (Cyclic.det (a i) (a j)) *
      ∏ k ∈ (Finset.univ.erase i).erase j, l (a k)) =
    atPair x (D a) * PolarVolumes.Fields.det (chart a x i) (chart a x j) := by
  have he : D a = l (a i) * (l (a j) * ∏ k ∈ (Finset.univ.erase i).erase j, l (a k)) := by
    rw [Finset.mul_prod_erase _ (fun k => l (a k)) (by simp [hne]),
      Finset.mul_prod_erase _ (fun k => l (a k)) (Finset.mem_univ i), D]
  rw [he, map_mul, map_mul, map_mul, atPair_l, atPair_l]
  have hc (r : R) : atPair x (C r) = r := by simp [atPair]
  rw [hc]
  simp only [chart, scale, PolarVolumes.Fields.det, Cyclic.det]
  have h₁ := Ring.mul_inverse_cancel _ (h i)
  have h₂ := Ring.mul_inverse_cancel _ (h j)
  generalize atPair x (∏ k ∈ (Finset.univ.erase i).erase j, l (a k)) = p
  generalize 1 - paired (a i) x = b at h₁ ⊢
  generalize 1 - paired (a j) x = c at h₂ ⊢
  calc
    _ = (b * Ring.inverse b) * (c * Ring.inverse c) *
        (((a i).1 * (a j).2 - (a i).2 * (a j).1) * p) := by rw [h₁, h₂, one_mul, one_mul]
    _ = _ := by ring

variable [Algebra ℚ R]

def signed := half R * twiceArea σ (chart a x)

theorem eval_N (hσ : ∀ i, σ i ≠ i) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    atPair x (N σ a o) = atPair x (D a) * signed σ a x := by
  have he := congrArg (atPair x) (cyclic_aff σ a o hσ)
  rw [map_mul, map_ofNat, map_sum] at he
  simp_rw [fun i => edge_eval a x i (σ i) h (hσ i), ← Finset.mul_sum] at he
  unfold signed twiceArea
  rw [mul_left_comm, ← he, ← mul_assoc, mul_comm (half R), two_half, one_mul]

theorem twice_eval_N (hσ : ∀ i, σ i ≠ i) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    2 * atPair x (N σ a o) = atPair x (D a) * twiceArea σ (chart a x) := by
  rw [eval_N σ a o x hσ h, signed, mul_left_comm, ← mul_assoc 2, two_half, one_mul]

theorem signed_quotient (hσ : ∀ i, σ i ≠ i) (hD : IsUnit (atPair x (D a))) :
    signed σ a x = Ring.inverse (atPair x (D a)) * atPair x (N σ a o) := by
  rw [eval_N σ a o x hσ ((unit_D a x).mp hD), Ring.inverse_mul_cancel_left _ _ hD]

theorem unit_nat (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
  simpa only [map_natCast] using
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ R)

theorem unit_mass_iff (hσ : ∀ i, σ i ≠ i) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    IsUnit (mass σ (chart a x)) ↔ IsUnit (atPair x (N σ a o)) := by
  have h₃ : IsUnit (3 : R) := by simpa using unit_nat (R := R) 3 (by decide)
  have hh : IsUnit (half R) := (IsUnit.mul_iff.mp
    (show IsUnit (2 * half R) by rw [two_half]; exact isUnit_one)).2
  rw [eval_N σ a o x hσ h, mass, signed, IsUnit.mul_iff, IsUnit.mul_iff,
    IsUnit.mul_iff, and_iff_right h₃, and_iff_right hh, and_iff_right ((unit_D a x).mpr h)]

end RoundTwo.Clearing

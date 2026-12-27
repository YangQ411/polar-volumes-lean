import Equality.Algebra
import Mathlib.RingTheory.Adjoin.PowerBasis

/-! Two exact degree losses. The generated subalgebra and evaluation image
are compared with common endpoints, without a size comparison between them. -/
noncomputable section
namespace RoundFour
open IntermediateField Polynomial Module

variable {A : Type} [CommRing A] [Algebra ℚ A] [FiniteDimensional ℚ A]

theorem value_defects (e : A →ₐ[ℚ] ℝ) (v : A) {b : ℕ} (hb : finrank ℚ A ≤ b) :
    b - finrank ℚ ℚ⟮e v⟯ =
      (b - finrank ℚ A) + finrank ℚ (LinearMap.ker e.toLinearMap) +
        (finrank ℚ e.range - finrank ℚ ℚ⟮e v⟯) ∧
    b - finrank ℚ ℚ⟮e v⟯ =
      (b - finrank ℚ A) + (finrank ℚ A - finrank ℚ (Algebra.adjoin ℚ {v})) +
        finrank ℚ (LinearMap.ker (e.comp (Algebra.adjoin ℚ {v}).val).toLinearMap) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := value_bounds e v
  obtain ⟨hg, he⟩ := value_losses e v
  omega

theorem field_iff_injective (e : A →ₐ[ℚ] ℝ) : IsField A ↔ Function.Injective e := by
  constructor
  · intro hf
    let := hf.toField
    exact e.toRingHom.injective
  · intro hi
    have : IsDomain A := hi.isDomain e
    exact isField_of_isIntegral_of_isField' (Field.toIsField ℚ)

theorem value_gap_iff (e : A →ₐ[ℚ] ℝ) (v : A) :
    IsField e.range ∧ ℚ⟮e v⟯.toSubalgebra ≤ e.range ∧
    (finrank ℚ ℚ⟮e v⟯ < finrank ℚ e.range ↔ ℚ⟮e v⟯.toSubalgebra ≠ e.range) := by
  have : FiniteDimensional ℚ e.range := Module.Finite.range e.toLinearMap
  have h : ℚ⟮e v⟯.toSubalgebra ≤ e.range := by
    rw [← value_image]
    exact AlgHom.range_comp_le_range _ _
  refine ⟨isField_of_isIntegral_of_isField' (Field.toIsField ℚ), h, ?_⟩
  change finrank ℚ ℚ⟮e v⟯.toSubalgebra < finrank ℚ e.range ↔ _
  constructor
  · intro hlt heq
    rw [heq] at hlt
    exact (lt_irrefl _ hlt)
  · intro hne
    exact lt_of_not_ge (fun hge => hne (Subalgebra.eq_of_le_of_finrank_le h hge))

omit [FiniteDimensional ℚ A] in
theorem value_collision (v : A) {K : Type*} [Field K] [Algebra ℚ K] (f g : A →ₐ[ℚ] K)
    (hne : f ≠ g) (heq : f v = g v) : Algebra.adjoin ℚ {v} ≠ ⊤ := by
  intro ht
  apply hne
  apply AlgHom.ext_of_adjoin_eq_top ht
  intro x hx
  rw [Set.mem_singleton_iff.mp hx, heq]

omit [FiniteDimensional ℚ A] in
theorem value_nilpotent (e : A →ₐ[ℚ] ℝ) {x : A} (hx : IsNilpotent x) : e x = 0 :=
  isNilpotent_iff_eq_zero.mp (hx.map e)

omit [FiniteDimensional ℚ A] in
theorem value_zero_product (e : A →ₐ[ℚ] ℝ) {x y : A} (h : x * y = 0) :
    e x = 0 ∨ e y = 0 := by
  apply mul_eq_zero.mp
  rw [← map_mul, h, map_zero]

theorem value_minpolys (e : A →ₐ[ℚ] ℝ) (v : A) :
    minpoly ℚ (e v) ∣ minpoly ℚ v ∧ minpoly ℚ v ∣ valuePoly v ∧
    (minpoly ℚ v).natDegree = finrank ℚ (Algebra.adjoin ℚ {v}) ∧
    (minpoly ℚ (e v)).natDegree = finrank ℚ ℚ⟮e v⟯ := by
  have hi := IsIntegral.of_finite ℚ v
  refine ⟨minpoly.dvd ℚ (e v) ?_, minpoly.dvd ℚ v (value_constraints e v).2.2.2.1,
    (PowerBasis.finrank (Algebra.adjoin.powerBasis hi)).symm,
    (IntermediateField.adjoin.finrank (hi.map e)).symm⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

end RoundFour

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

noncomputable section
namespace RoundFour
open IntermediateField Polynomial Module

variable {A : Type} [CommRing A] [Algebra ℚ A] [FiniteDimensional ℚ A]

/-- Characteristic polynomial on the whole algebra, retaining multiplicities.
No evaluation map or chosen root enters this definition. -/
def valuePoly (v : A) : Polynomial ℚ :=
  LinearMap.charpoly (Algebra.lmul ℚ A v)

theorem value_constraints (e : A →ₐ[ℚ] ℝ) (v : A) :
    (valuePoly v).Monic ∧ valuePoly v ≠ 0 ∧ (valuePoly v).natDegree = finrank ℚ A ∧
    aeval v (valuePoly v) = 0 ∧ aeval (e v) (valuePoly v) = 0 := by
  have hm : (valuePoly v).Monic := LinearMap.charpoly_monic _
  have ha : aeval v (valuePoly v) = 0 := Algebra.aeval_self_charpoly_lmul v
  refine ⟨hm, hm.ne_zero, LinearMap.charpoly_natDegree _, ha, ?_⟩
  rw [aeval_algHom_apply, ha, map_zero]

/-- A degree-bounded monic annihilator detects maximal degree by irreducibility. -/
theorem value_arithmetic (e : A →ₐ[ℚ] ℝ) (v : A) {b : ℕ} (hb : finrank ℚ A ≤ b) :
    finrank ℚ ℚ⟮e v⟯ = b ↔ (valuePoly v).natDegree = b ∧ Irreducible (valuePoly v) := by
  obtain ⟨hm, _, hd, _, ha⟩ := value_constraints e v
  have hi : IsIntegral ℚ (e v) := ⟨valuePoly v, hm, ha⟩
  rw [IntermediateField.adjoin.finrank hi]
  constructor
  · intro he
    have hdiv := minpoly.dvd ℚ (e v) ha
    have hf := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm hdiv
      (hd.trans_le (hb.trans_eq he.symm))
    rw [hf]
    exact ⟨he, minpoly.irreducible hi⟩
  · rintro ⟨he, hirr⟩
    rwa [← minpoly.eq_of_irreducible_of_monic hirr ha hm]


/-- Any basis gives the same polynomial, using just rational multiplication coordinates. -/
theorem value_matrix (v : A) {n : ℕ} (B : Basis (Fin n) ℚ A) :
    valuePoly v = Matrix.charpoly (fun i j : Fin n => B.repr (v * B j) i) := by
  rw [valuePoly, ← LinearMap.charpoly_toMatrix _ B]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

/-- On the generated algebra the exact image is the simple field of the real value. -/
theorem value_image (e : A →ₐ[ℚ] ℝ) (v : A) :
    (e.comp (Algebra.adjoin ℚ {v}).val).range = ℚ⟮e v⟯.toSubalgebra := by
  have hi : IsIntegral ℚ (e v) := (IsIntegral.of_finite ℚ v).map e
  rw [Subalgebra.range_comp_val, AlgHom.map_adjoin_singleton,
    adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]

/-- Rank-nullity on the generated algebra and on the full algebra separately. -/
theorem value_losses (e : A →ₐ[ℚ] ℝ) (v : A) :
    finrank ℚ ℚ⟮e v⟯ +
      finrank ℚ (LinearMap.ker (e.comp (Algebra.adjoin ℚ {v}).val).toLinearMap) =
      finrank ℚ (Algebra.adjoin ℚ {v}) ∧
    finrank ℚ e.range + finrank ℚ (LinearMap.ker e.toLinearMap) = finrank ℚ A := by
  refine ⟨?_, e.toLinearMap.finrank_range_add_finrank_ker⟩
  change finrank ℚ ℚ⟮e v⟯.toSubalgebra + _ = _
  rw [← value_image]
  exact (e.comp (Algebra.adjoin ℚ {v}).val).toLinearMap.finrank_range_add_finrank_ker

theorem value_bounds (e : A →ₐ[ℚ] ℝ) (v : A) :
    (finrank ℚ ℚ⟮e v⟯ ≤ finrank ℚ (Algebra.adjoin ℚ {v}) ∧
      finrank ℚ (Algebra.adjoin ℚ {v}) ≤ finrank ℚ A) ∧
    (finrank ℚ ℚ⟮e v⟯ ≤ finrank ℚ e.range ∧ finrank ℚ e.range ≤ finrank ℚ A) := by
  obtain ⟨hg, he⟩ := value_losses e v
  refine ⟨⟨(Nat.le_add_right _ _).trans_eq hg, (Algebra.adjoin ℚ {v}).toSubmodule.finrank_le⟩,
    ?_, (Nat.le_add_right _ _).trans_eq he⟩
  change finrank ℚ ℚ⟮e v⟯.toSubalgebra ≤ _
  rw [← value_image]
  exact Submodule.finrank_mono (s := (e.comp (Algebra.adjoin ℚ {v}).val).range.toSubmodule)
    (t := LinearMap.range e.toLinearMap) (AlgHom.range_comp_le_range _ _)

theorem value_structural (e : A →ₐ[ℚ] ℝ) (v : A) {b : ℕ} (hb : finrank ℚ A ≤ b) :
    finrank ℚ ℚ⟮e v⟯ = b ↔
      finrank ℚ A = b ∧ IsField A ∧ Algebra.adjoin ℚ {v} = ⊤ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := value_bounds e v
  constructor
  · intro h
    have ha := hb.antisymm (h.symm.trans_le (h1.trans h2))
    have hg := h2.antisymm ((ha.trans h.symm).trans_le h1)
    have hr := h4.antisymm ((ha.trans h.symm).trans_le h3)
    have hk := (value_losses e v).2
    rw [hr, Nat.add_eq_left] at hk
    have hinj : Function.Injective e := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
    have : IsDomain A := hinj.isDomain e
    refine ⟨ha, isField_of_isIntegral_of_isField' (Field.toIsField ℚ), ?_⟩
    apply Subalgebra.toSubmodule_injective
    change (Algebra.adjoin ℚ {v}).toSubmodule = ⊤
    exact Submodule.eq_top_of_finrank_eq hg
  · rintro ⟨ha, hf, hg⟩
    have hinj : Function.Injective e.toLinearMap := by
      let := hf.toField
      exact e.toRingHom.injective
    change finrank ℚ ℚ⟮e v⟯.toSubalgebra = _
    rw [← value_image, Subalgebra.range_comp_val, hg, Algebra.map_top]
    exact (LinearMap.finrank_range_of_inj hinj).trans ha

end RoundFour

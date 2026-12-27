import RoundTwo.DBase
import RoundTwo.CData
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! Primitive representatives for the historical parameter field. -/

namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen Polynomial
open scoped nonZeroDivisors

/-- Clear coefficients and remove content before any evaluation of parameters.
The relation over the fraction field is retained up to an invertible scalar. -/
theorem primitiveLift (k : ℕ) (μ : Polynomial (K k)) (hm : Irreducible μ)
    (hd : μ.natDegree = budget (k+3)) :
    ∃ F : Polynomial (Params k), F.IsPrimitive ∧ 0 < F.natDegree ∧
      F.natDegree = budget (k+3) ∧ F.leadingCoeff ≠ 0 ∧
      Irreducible (F.map (algebraMap (Params k) (K k))) ∧
      Associated (F.map (algebraMap (Params k) (K k))) μ := by
  let _ : StrongNormalizationMonoid (Params k) := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid (Params k) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Params k)
  let ι := algebraMap (Params k) (K k)
  let P := IsLocalization.integerNormalization (Params k)⁰ μ
  obtain ⟨b, hb, eq⟩ := IsLocalization.integerNormalization_spec (Params k)⁰ μ
  have hb' : ι b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hP : P.map ι = C (ι b) * μ := by
    rw [← IsScalarTower.algebraMap_smul (K k) b μ, ← C_mul'] at eq
    exact eq
  have hcontent : ι P.content ≠ 0 := by
    apply (map_ne_zero_iff ι (IsFractionRing.injective (Params k) (K k))).2
    exact mt content_eq_zero_iff.mp
      (mt (IsLocalization.integerNormalization_eq_zero_iff le_rfl μ).mp hm.ne_zero)
  have hassoc : Associated (P.primPart.map ι) μ := by
    have e : C (ι P.content) * P.primPart.map ι = C (ι b) * μ := by
      rw [← hP, ← map_C, ← Polynomial.map_mul, ← eq_C_content_mul_primPart]
    refine (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hcontent).map C)).trans ?_
    rw [e]
    exact (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hb').map C)).symm
  have hdeg : P.primPart.natDegree = budget (k+3) := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective (f := ι)
      (IsFractionRing.injective (Params k) (K k)), hP, natDegree_C_mul hb', hd]
  exact ⟨P.primPart, P.isPrimitive_primPart, by rw [hdeg]; exact Nat.succ_pos _,
    hdeg, leadingCoeff_ne_zero.mpr P.primPart_ne_zero, hassoc.symm.irreducible hm, hassoc⟩

end RoundTwoPlus

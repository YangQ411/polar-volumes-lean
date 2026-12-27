import RoundTwo.ClearingIncidence
import RoundTwo.CyclicRestriction
import Results.Separation

/-! # Identification of the regular scalar, generic value and separation maps -/

noncomputable section
namespace RoundTwo.Clearing

open MvPolynomial PolarVolumes.Incidence PolarVolumes.Fields RoundTwo.Cyclic

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι) (x : R × R)

variable [Algebra ℚ R]

theorem regular_value (hσ : ∀ i, σ i ≠ i) :
    regularValue σ = value σ (genericPt σ).val.1 o (genericPt σ).val.2 := by
  rw [value, ← signed_quotient σ _ o _ hσ ((unit_D _ _).mpr (genericPt σ).property.1),
    signed, regularValue, half, mul_comm]

theorem points_value (hσ : ∀ i, σ i ≠ i) (h : localized σ a o x) :
    (points σ o hσ R).symm ⟨(a,x),h⟩ (regularValue σ) = value σ a o x := by
  obtain ⟨ha,hx⟩ := coordinates σ a o x hσ h
  rw [regular_value σ o hσ, value_natural σ _ o _ _ hσ (localized_generic σ o hσ), ha, hx]

open IntermediateField

/-- Valid for the algebra supplied by the generic-fiber comparison and any
fraction-field presentation satisfying that same projection identity. -/
theorem generic_compatible {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
    [Algebra K E] [Algebra (Coord σ ℚ) E] [IsFractionRing (Coord σ ℚ) E]
    [Algebra (Poly ℚ ι) K] [IsFractionRing (Poly ℚ ι) K] [FiniteDimensional K E]
    (hσ : ∀ i, σ i ≠ i)
    (hproj : ∀ r : Poly ℚ ι, algebraMap K E (algebraMap (Poly ℚ ι) K r) =
      algebraMap (Coord σ ℚ) E (projection σ r)) :
    let g := IsScalarTower.toAlgHom ℚ (Coord σ ℚ) E
    let y := mapPair g (genericPt σ).val.2
    let b := mapPair g ∘ (genericPt σ).val.1
    let f := value σ b o y
    localized σ b o y ∧ f ≠ 0 ∧ adjoin K ({y.1,y.2} : Set E) = K⟮f⟯ ∧
      K⟮f⟯ = ⊤ ∧
      (∀ (Ω : Type) [Field Ω] [Algebra K Ω] (φ ψ : E →ₐ[K] Ω), φ f = ψ f → φ = ψ) := by
  intro g y b f
  obtain ⟨hc,hf,heq,ht⟩ := fieldGeneration σ (K := K) (E := E) hproj
  have hv : f = twiceArea σ (chart b y) / 2 := value_field σ o b y hσ hc
  rw [hv]
  exact ⟨(localized_iff σ b o y hσ).mpr hc, hf, heq, ht,
    fun _ _ _ => separateByValue _ ht⟩

/-- The same witness as the generic-fiber comparison, with all parameter
polynomials evaluated via the projection. Packaging the result with abstract
fields keeps the canonical rational algebra fixed throughout the proof. -/
def recoversValue (K E : Type) [Field K] [Field E] [CharZero E]
    [Algebra K E] [Algebra (Coord σ ℚ) E] :
    Prop :=
  let g := IsScalarTower.toAlgHom ℚ (Coord σ ℚ) E
  let y := mapPair g (genericPt σ).val.2
  let b := mapPair g ∘ (genericPt σ).val.1
  let f := value σ b o y
  localized σ b o y ∧ f ≠ 0 ∧ adjoin K ({y.1,y.2} : Set E) = K⟮f⟯ ∧
    K⟮f⟯ = ⊤ ∧
    (∀ (Ω : Type) [Field Ω] [Algebra K Ω] (φ ψ : E →ₐ[K] Ω), φ f = ψ f → φ = ψ)

theorem generic_value (n : ℕ) (i : Fin (n + 3)) :
    let s := finRotate (n + 3)
    let B := Poly ℚ (Fin (n + 3))
    let T := Coord s ℚ
    let _ : IsDomain T := (incidenceIrreducibility n ℚ).1
    let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
    let K := FractionRing B
    let E := FractionRing T
    ∃ (_ : Algebra K E),
      (∀ r : B, algebraMap K E (algebraMap B K r) = algebraMap T E (projection s r)) ∧
      FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧ recoversValue s i K E := by
  intro s B T hT hC K E
  obtain ⟨alg, _, hproj, _, hfin, hsep, _⟩ := incidenceGenericFiniteness n
  exact ⟨alg, hproj, hfin, hsep,
    generic_compatible s i (K := K) (E := E) (Cyclic.rotate_ne n) hproj⟩

theorem separated {Ω : Type} [Field Ω] [CharZero Ω] {g : Poly ℚ ι}
    (hσ : ∀ i, σ i ≠ i) (h : SeparatedOpen σ g) (b : ι → Ω × Ω)
    (hg : tupleEval ℚ b g ≠ 0) (y z : Ω × Ω)
    (hy : localized σ b o y) (hz : localized σ b o z)
    (he : value σ b o y = value σ b o z) : y = z := by
  have hy' := (localized_iff σ b o y hσ).mp hy
  have hz' := (localized_iff σ b o z hσ).mp hz
  rw [value_field σ o b y hσ hy', value_field σ o b z hσ hz'] at he
  exact specialized_separation σ h b hg y z hy' hz' he

end RoundTwo.Clearing

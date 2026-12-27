import Results.Dominance
import Results.GenericFiber
import Mathlib.RingTheory.Localization.LocalizationLocalization

open scoped TensorProduct nonZeroDivisors
open PolarVolumes.GenericFiber
namespace PolarVolumes.Incidence
noncomputable section

section Morphism
variable {R T : Type} [CommRing R] [CommRing T] [IsDomain R] [IsDomain T]
  [Algebra ℚ R] [Algebra ℚ T]

/-- All relative structures are formed from the specified morphism. In
particular an unrelated chart-localization algebra cannot be inferred here. -/
def FiniteOverGeneric (p : R →ₐ[ℚ] T) : Prop :=
  let _ : Algebra R T := p.toRingHom.toAlgebra
  let K := FractionRing R
  let E := FractionRing T
  ∃ (_ : Algebra K E) (_ : IsScalarTower R K E),
    (∀ r : R, algebraMap K E (algebraMap R K r) = algebraMap T E (p r)) ∧
    Function.Bijective (comparison K E R T) ∧ FiniteDimensional K E ∧
    Algebra.IsSeparable K E ∧ IsField (K ⊗[R] T) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω],
      IsReduced (Ω ⊗[K] (K ⊗[R] T)) ∧
      Nonempty ((Ω ⊗[K] (K ⊗[R] T)) ≃ₐ[Ω] Fin (Module.finrank K E) → Ω)) ∧
    (∃ g : R, g ≠ 0 ∧ Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] T) ∧
      Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] T))

theorem frac_trdeg (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R]
    [CharZero (FractionRing R)] :
    Algebra.trdeg ℚ (FractionRing R) = Algebra.trdeg ℚ R := by
  have ht := trdeg_add_eq ℚ R (A := FractionRing R)
  let _ := IsLocalization.isAlgebraic (FractionRing R) R⁰
  rw [trdeg_eq_zero (R := R),add_zero] at ht
  exact ht.symm

theorem finiteOverGeneric_of_injective [IsNoetherianRing R] [Algebra.FiniteType ℚ T]
    [CharZero (FractionRing R)] [CharZero (FractionRing T)]
    (p : R →ₐ[ℚ] T) (hp : Function.Injective p) (d : ℕ)
    (hr : Algebra.trdeg ℚ R = d) (ht : Algebra.trdeg ℚ T = d) :
    FiniteOverGeneric p := by
  let _ : Algebra R T := p.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ R T := IsScalarTower.of_algebraMap_eq fun x => (p.commutes x).symm
  let _ := Algebra.FiniteType.of_restrictScalars_finiteType ℚ R T
  let _ : Algebra.FinitePresentation R T := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let K := FractionRing R
  let E := FractionRing T
  have hinj : Function.Injective (algebraMap R E) := (IsFractionRing.injective T E).comp hp
  let φ : K →+* E := IsFractionRing.lift hinj
  let _ : Algebra K E := φ.toAlgebra
  let _ : IsScalarTower R K E :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap hinj r).symm
  have hk := (frac_trdeg R).trans hr
  have he := (frac_trdeg T).trans ht
  obtain ⟨hb,hf,hs⟩ := finite_separable_generic_fiber K E R T d hk he
  exact ⟨inferInstance, inferInstance, fun r => IsFractionRing.lift_algebraMap hinj r, hb, hf, hs,
    (genericEquiv K E R T d hk he).toMulEquiv.isField (Field.toIsField E),
    fun Ω _ _ _ => (geometric_generic_fiber K E R T Ω d hk he).2,
    finite_etale_open K E R T d hk he⟩
end Morphism

/-- For every labeled polygon size at least three, the generic fiber of
the actual projection is a finite separable field. It splits geometrically,
and the full inverse image of some nonempty principal open is finite étale. -/
theorem incidenceGenericFiniteness (n : ℕ) :
    let _ := (incidenceIrreducibility n ℚ).1
    FiniteOverGeneric (projection (finRotate (n+3))) := by
  let σ := finRotate (n+3)
  let R := Poly ℚ (Fin (n+3))
  let T := Coord σ ℚ
  let _ : IsDomain T := (incidenceIrreducibility n ℚ).1
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  obtain ⟨i,h1,h2⟩ := cycle_pair n
  have hne : polynomial σ ℚ ≠ 0 := poly_ne_zero σ i h1 h2
  -- The chart localization is used only to compute absolute invariants.
  let _ : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr
    (IsLocalization.injective (M := Submonoid.powers (polynomial σ ℚ)) T
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hne)))
  let _ : Algebra.FiniteType R T := Algebra.FinitePresentation.of_finiteType.mpr
    (IsLocalization.Away.finitePresentation (polynomial σ ℚ))
  let _ : Algebra.FiniteType ℚ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hr : Algebra.trdeg ℚ R = ↑((n+3)*2) := by
    simp [R,Poly,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype]
  have ht := trdeg_add_eq ℚ R (A := T)
  let _ := IsLocalization.isAlgebraic T (Submonoid.powers (polynomial σ ℚ))
  rw [trdeg_eq_zero (R := R),add_zero] at ht
  exact finiteOverGeneric_of_injective _ (incidenceDominance n) _ hr (ht.symm.trans hr)

end
end PolarVolumes.Incidence

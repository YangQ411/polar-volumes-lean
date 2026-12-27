import Results.Separation
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.Polynomial.Taylor

open scoped TensorProduct nonZeroDivisors
open PolarVolumes.Specialization Polynomial IntermediateField TrivSqZeroExt
noncomputable section
namespace PolarVolumes.Presentation

section
variable {L B : Type} [CommRing L] [CommRing B] [Algebra L B]
open scoped DualNumber

/-- A nonunit derivative would yield two coincident reductions but
different lifts into the dual numbers of the derivative quotient. -/
theorem derivative_unit [Algebra.FormallyUnramified L B]
    {p : L[X]} (h : IsAdjoinRoot B p) : IsUnit (aeval h.root p.derivative) := by
  let I := Ideal.span ({aeval h.root p.derivative} : Set B)
  let C := B ⧸ I
  let q : B →ₐ[L] C := Ideal.Quotient.mkₐ L I
  let j : B →ₐ[L] C[ε] := (inlAlgHom L C C).comp q
  let π : C[ε] →ₐ[L] C := fstHom L C C
  have hz : j (aeval h.root p.derivative) = 0 := by
    have e : q (aeval h.root p.derivative) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [show j = _ from rfl,AlgHom.comp_apply,e,map_zero]
  have hroot : aeval (j h.root + ε) p = 0 := by
    rw [aeval_add_of_sq_eq_zero _ _ _ DualNumber.eps_pow_two, aeval_algHom_apply,
      aeval_algHom_apply, h.aeval_root_self, map_zero, hz, zero_mul, add_zero]
  let j' := h.liftHom _ hroot
  have hj : j' h.root = j h.root + ε := h.liftHom_root hroot
  have hq : aeval (q h.root) p = 0 := by
    rw [aeval_algHom_apply, h.aeval_root_self, map_zero]
  have he : π.comp j' = π.comp j := by
    apply (h.eq_liftHom hq _ _).trans (h.eq_liftHom hq _ _).symm
    · rw [AlgHom.comp_apply,hj,map_add]
      change q h.root + (0 : C) = q h.root
      rw [add_zero]
    · rfl
  have hi : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2,kerIdeal_sq C C⟩
  have eq := Algebra.FormallyUnramified.lift_unique' π hi j' j he
  rw [eq] at hj
  have e1 : (1 : C) = 0 := by
    have e := congrArg TrivSqZeroExt.snd hj
    simpa [j] using e.symm
  apply Ideal.span_singleton_eq_top.mp
  apply (Ideal.eq_top_iff_one I).mpr
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rw [map_one]
  exact e1

/-- Pull the inverse derivative back to a polynomial and use the kernel
description to obtain a Bézout identity over the base ring. -/
theorem bezout [Algebra.FormallyUnramified L B]
    {p : L[X]} (h : IsAdjoinRoot B p) : p.Separable := by
  have hu := derivative_unit h
  rw [h.aeval_root_eq_map] at hu
  obtain ⟨b,hb⟩ := h.map_surjective (↑(hu.unit⁻¹) : B)
  have hd : p ∣ 1 - b*p.derivative := by
    apply h.map_eq_zero_iff.mp
    rw [map_sub,map_one,map_mul,hb,show (↑(hu.unit⁻¹) : B) * h.map p.derivative = 1 from
      Units.inv_mul hu.unit,sub_self]
  obtain ⟨a,ha⟩ := hd
  exact (Polynomial.separable_def' p).mpr ⟨a,b,by rw [mul_comm a,←ha,sub_add_cancel]⟩

/-- Maps to field extensions correspond exactly to roots, with evaluation
on the chosen generator as the forward map. -/
def points {p : L[X]} (h : IsAdjoinRoot B p) (Ω : Type) [Field Ω] [Algebra L Ω] :
    (B →ₐ[L] Ω) ≃ {z : Ω // aeval z p = 0} where
  toFun φ := ⟨φ h.root, by rw [aeval_algHom_apply,h.aeval_root_self,map_zero]⟩
  invFun z := h.liftHom z.val z.property
  left_inv φ := (h.eq_liftHom _ φ rfl).symm
  right_inv z := Subtype.ext (h.liftHom_root z.property)

theorem split [Nontrivial L] [Module.Finite L B] [Module.Free L B] [Algebra.Etale L B]
    (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] :
    IsReduced (Ω ⊗[L] B) ∧
    Nonempty ((Ω ⊗[L] B) ≃ₐ[Ω] Fin (Module.finrank L B) → Ω) := by
  obtain ⟨n,⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun Ω (Ω ⊗[L] B)
  have hr := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_pi, Fintype.card_fin] at hr
  exact ⟨Algebra.FormallyUnramified.isReduced_of_field Ω _,hr.symm ▸ ⟨e⟩⟩

def Presents (L B : Type) [CommRing L] [CommRing B] [Algebra L B] (y : B) (d : ℕ) : Prop :=
  let p := minpoly L y
  p.Monic ∧ p.Separable ∧ p.natDegree = d ∧ IsUnit (aeval y p.derivative) ∧
  RingHom.ker (aeval y : L[X] →ₐ[L] B) = Ideal.span ({p} : Set L[X]) ∧
  (∃ e : AdjoinRoot p ≃ₐ[L] B, e (AdjoinRoot.root p) = y) ∧
  (∃ b : Module.Basis (Fin p.natDegree) L B, ∀ i, b i = y ^ (i : ℕ)) ∧
  Module.Free L B ∧ Module.finrank L B = d ∧
  (∀ (Ω : Type) [Field Ω] [Algebra L Ω],
    ∃ e : (B →ₐ[L] Ω) ≃ {z : Ω // aeval z p = 0}, ∀ φ, (e φ).val = φ y) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosed Ω],
    IsReduced (Ω ⊗[L] B) ∧ Nonempty ((Ω ⊗[L] B) ≃ₐ[Ω] Fin d → Ω))

theorem presentation [IsDomain L] [IsDomain B] [Module.IsTorsionFree L B] [IsIntegrallyClosed L]
    [Algebra.Etale L B] [Module.Finite L B] (y : B) (hy : Algebra.adjoin L {y} = ⊤)
    (d : ℕ) (hd : (minpoly L y).natDegree = d) : Presents L B y d := by
  let i : IsIntegral L y := Algebra.IsIntegral.isIntegral _
  let H := IsAdjoinRootMonic.mkOfAdjoinEqTop i hy
  have hr : H.root = y := IsAdjoinRoot.mkOfAdjoinEqTop_root i hy
  have hu := derivative_unit H.toIsAdjoinRoot
  rw [hr] at hu
  let _ := Module.Free.of_basis H.basis
  refine ⟨H.monic,bezout H.toIsAdjoinRoot,hd,hu,H.ker_map,⟨H.adjoinRootAlgEquiv,hr⟩,
    ⟨H.basis,fun j => (H.basis_apply j).trans (by rw [hr])⟩,Module.Free.of_basis H.basis,
    H.finrank.trans hd,?_,?_⟩
  · intro Ω _ _
    exact ⟨points H.toIsAdjoinRoot Ω,fun φ => congrArg φ hr⟩
  · intro Ω _ _ _
    rw [← H.finrank.trans hd]
    exact split Ω
end

section
variable (R T : Type) [CommRing R] [CommRing T] [IsDomain R] [IsDomain T]
  (K E : Type) [Field K] [Field E] [Algebra K E]
  [Algebra R K] [IsFractionRing R K] [Algebra T E] [IsFractionRing T E]

/-- The presentation over the basic open has the same monic polynomial
and rank after passing to the parameter function field. -/
def Matches (π : R →+* T) (f : T) (g : R) : Prop :=
  let _ := π.toAlgebra
  let L := Localization.Away g
  let B := L ⊗[R] T
  let y := (1 : L) ⊗ₜ[R] f
  Presents L B y (Module.finrank K E) ∧
    ∃ (_ : Algebra L K) (_ : IsScalarTower R L K),
      (minpoly L y).map (algebraMap L K) = minpoly K (algebraMap T E f)

omit [IsFractionRing R K] [IsFractionRing T E] [IsDomain R] [IsDomain T] in
theorem tensor_compat [Algebra R T] [Algebra R E] [IsScalarTower R K E] [IsScalarTower R T E]
    (g : R) [Algebra (Localization.Away g) K] [IsScalarTower R (Localization.Away g) K] :
    let L := Localization.Away g
    let _ := ((algebraMap K E).comp (algebraMap L K)).toAlgebra
    ∃ j : L ⊗[R] T →ₐ[L] E, ∀ f : T, j (1 ⊗ₜ[R] f) = algebraMap T E f := by
  intro L alg
  let _ : IsScalarTower L K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R K E,IsScalarTower.algebraMap_apply R L K]
    rfl
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId L E) (IsScalarTower.toAlgHom R T E)
    (fun _ _ => Commute.all _ _), ?_⟩
  intro f
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  rfl

omit [IsFractionRing T E] in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem presentation_of_open [IsIntegrallyClosed R] [FiniteDimensional K E]
    (π : R →+* T) (f : T) (g : R) (hg : g ≠ 0)
    (ho : GoodProjection R T π f g)
    (hp : ∀ r : R, algebraMap K E (algebraMap R K r) = algebraMap T E (π r))
    (he : K⟮algebraMap T E f⟯ = ⊤) : Matches R T K E π f g := by
  let _ : Algebra R T := π.toAlgebra
  let _ : Algebra R E := ((algebraMap T E).comp π).toAlgebra
  let _ : IsScalarTower R T E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun r => (hp r).symm
  let L := Localization.Away g
  let B := L ⊗[R] T
  let y := (1 : L) ⊗ₜ[R] f
  have hM : Submonoid.powers g ≤ R⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hg)
  let _ : IsDomain L := IsLocalization.Away.isDomain L hg
  let _ : IsIntegrallyClosed L := isIntegrallyClosed_of_isLocalization L _ hM
  have hgk : IsUnit (algebraMap R K g) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hg)
  let _ : Algebra L K := (IsLocalization.Away.lift g hgk).toAlgebra
  let _ : IsScalarTower R L K := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq g hgk r).symm
  let _ : IsFractionRing L K := IsFractionRing.isFractionRing_of_isLocalization _ L K hM
  have hgt : algebraMap R T g ≠ 0 := by
    intro h
    have he' := hp g
    change algebraMap R T g = 0 at h
    change algebraMap K E (algebraMap R K g) = algebraMap T E (algebraMap R T g) at he'
    rw [h,map_zero] at he'
    exact (hgk.map (algebraMap K E)).ne_zero he'
  let _ : IsLocalization (Submonoid.powers (algebraMap R T g)) B := by
    rw [← Submonoid.map_powers]
    change IsLocalization (Algebra.algebraMapSubmonoid T (Submonoid.powers g))
      (Localization.Away g ⊗[R] T)
    infer_instance
  let _ : IsDomain B := IsLocalization.Away.isDomain B hgt
  let _ : Algebra L E := ((algebraMap K E).comp (algebraMap L K)).toAlgebra
  let _ : IsScalarTower L K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨j,hj⟩ := tensor_compat R T K E g
  let _ : Algebra B E := j.toRingHom.toAlgebra
  let _ : IsScalarTower L B E := IsScalarTower.of_algebraMap_eq (R := L) (S := B) (A := E)
    fun r => (j.commutes r).symm
  let _ : Module.IsTorsionFree L B := Module.isTorsionFree_iff_algebraMap_injective.mpr <| by
    intro a b hab
    apply IsFractionRing.injective L K
    apply (algebraMap K E).injective
    change algebraMap L E a = algebraMap L E b
    rw [IsScalarTower.algebraMap_apply L B E,hab,← IsScalarTower.algebraMap_apply L B E]
  have ho' : GoodOpen R T f g := ho
  let _ : Module.Finite L B := ho'.1
  let _ : Algebra.Etale L B := ho'.2.1
  have hi : IsIntegral L y := Algebra.IsIntegral.isIntegral _
  have hm := minpoly.isIntegrallyClosed_eq_field_fractions K E hi
  rw [show algebraMap B E y = algebraMap T E f from hj f] at hm
  have hd := (IsAdjoinRootMonic.mkOfPrimitiveElement
    (Algebra.IsIntegral.isIntegral _) he).finrank
  rw [hm,(minpoly.monic hi).natDegree_map] at hd
  exact ⟨presentation y ho'.2.2.1 _ hd.symm, inferInstance, inferInstance, hm.symm⟩
end

end PolarVolumes.Presentation

namespace PolarVolumes.Incidence
open PolarVolumes.Presentation

/-- On the very same open used for separation, the normalized value gives
the monic polynomial presentation, with free rank equal to the generic degree. -/
theorem monic_presentation (n : ℕ) :
    let σ := finRotate (n+3)
    let R := Poly ℚ (Fin (n+3))
    let T := Coord σ ℚ
    let _ : IsDomain T := (incidenceIrreducibility n ℚ).1
    let K := FractionRing R
    let E := FractionRing T
    ∃ (_ : Algebra K E),
      (∀ r : R, algebraMap K E (algebraMap R K r) = algebraMap T E (projection σ r)) ∧
      ∃ g : R, g ≠ 0 ∧ SeparatedOpen σ g ∧
        Matches R T K E (projection σ).toRingHom (regularValue σ) g := by
  intro σ R T ht K E
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  obtain ⟨alg,hproj,hfin,_,_,_,_,hgen,_⟩ := genericValueField n
  obtain ⟨g,hg,ho⟩ := exists_separated_open n
  refine ⟨alg,hproj,g,hg,ho,?_⟩
  apply presentation_of_open R T K E _ _ _ hg ho hproj
  have he := map_regularValue σ (IsScalarTower.toAlgHom ℚ T E)
  change algebraMap T E (regularValue σ) = _ at he
  rw [he]
  exact hgen

end PolarVolumes.Incidence
end

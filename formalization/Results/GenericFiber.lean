import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.TotallySplit
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The algebraic step in the generic incidence proof.

Let R → T be the inclusion induced by a dominant morphism of integral
affine varieties of equal finite transcendence degree over the rationals.
Write K and E for their fraction fields. The two compatible scalar towers
record the induced embedding of K into E, not an algebraicity assumption.
The actual tensor product K ⊗[R] T is identified with E over K.
-/

open scoped TensorProduct nonZeroDivisors
namespace PolarVolumes.GenericFiber
noncomputable section

universe u
variable (K E : Type u) [Field K] [Field E] [Algebra K E]

theorem algebraic_of_equal_dimension [CharZero K] [CharZero E] (d : ℕ)
    (hk : Algebra.trdeg ℚ K = d) (he : Algebra.trdeg ℚ E = d) :
    Algebra.IsAlgebraic K E := by
  have ht := trdeg_add_eq ℚ K (A := E)
  rw [hk,he] at ht
  apply trdeg_eq_zero_iff.mp
  by_contra hn
  have hle : (d : Cardinal.{u}) + 1 ≤ d := by
    conv_rhs => rw [← ht]
    exact add_le_add_right (Cardinal.one_le_iff_ne_zero.mpr hn) _
  have hlt : (d : Cardinal.{u}) < (d : Cardinal.{u}) + 1 := by
    exact_mod_cast Nat.lt_succ_self d
  exact hlt.not_ge hle

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]
  [Algebra R K] [Algebra R E] [Algebra T E]
  [IsScalarTower R T E] [IsScalarTower R K E]

def comparison : K ⊗[R] T →ₐ[K] E :=
  Algebra.TensorProduct.lift (Algebra.ofId K E) (IsScalarTower.toAlgHom R T E)
    (fun _ _ => Commute.all _ _)

theorem comparison_tmul (a : K) (x : T) :
    comparison K E R T (a ⊗ₜ[R] x) = algebraMap K E a * algebraMap T E x := by
  rw [comparison, Algebra.TensorProduct.lift_tmul]
  rfl

theorem comparison_t (x : T) :
    comparison K E R T ((1 : K) ⊗ₜ[R] x) = algebraMap T E x := by
  rw [comparison_tmul, map_one, one_mul]

variable [IsFractionRing R K] [IsFractionRing T E]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem comparison_injective : Function.Injective (comparison K E R T) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Algebra.algebraMapSubmonoid T R⁰) (comparison K E R T).toRingHom).mpr
  intro x y
  constructor
  · exact fun h => congrArg _ h
  · intro h
    change comparison K E R T ((1 : K) ⊗ₜ[R] x) =
      comparison K E R T ((1 : K) ⊗ₜ[R] y) at h
    rw [comparison_t, comparison_t] at h
    exact congrArg _ (IsFractionRing.injective T E h)

omit [IsFractionRing R K] in
theorem comparison_surjective [Algebra.IsAlgebraic K E] :
    Function.Surjective (comparison K E R T) := by
  let A := (comparison K E R T).range
  have mem (x : T) : algebraMap T E x ∈ A :=
    ⟨(1 : K) ⊗ₜ[R] x, comparison_t K E R T x⟩
  intro z
  change z ∈ A
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective T z
  rw [div_eq_mul_inv]
  exact A.mul_mem (mem x) (A.inv_mem_of_algebraic (x := ⟨_,mem y⟩)
    (Algebra.IsAlgebraic.isAlgebraic _))

variable [CharZero K] [CharZero E] [Algebra.FiniteType R T]

theorem finite_separable_generic_fiber (d : ℕ)
    (hk : Algebra.trdeg ℚ K = d) (he : Algebra.trdeg ℚ E = d) :
    Function.Bijective (comparison K E R T) ∧ FiniteDimensional K E ∧
    Algebra.IsSeparable K E := by
  let _ := algebraic_of_equal_dimension K E d hk he
  have surj := comparison_surjective K E R T
  let _ := Algebra.FiniteType.of_surjective _ surj
  let _ : Algebra.IsIntegral K E :=
    Algebra.isIntegral_def.mpr fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨⟨comparison_injective K E R T, surj⟩, Algebra.IsIntegral.finite, inferInstance⟩

/-- The actual generic tensor product, rather than just a field with the
same transcendence degree, is isomorphic to E over the parameter field. -/
def genericEquiv (d : ℕ)
    (hk : Algebra.trdeg ℚ K = d) (he : Algebra.trdeg ℚ E = d) :
    (K ⊗[R] T) ≃ₐ[K] E :=
  AlgEquiv.ofBijective _ (finite_separable_generic_fiber K E R T d hk he).1

theorem geometric_generic_fiber (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (d : ℕ) (hk : Algebra.trdeg ℚ K = d) (he : Algebra.trdeg ℚ E = d) :
    IsField (K ⊗[R] T) ∧ IsReduced (Ω ⊗[K] (K ⊗[R] T)) ∧
    Nonempty ((Ω ⊗[K] (K ⊗[R] T)) ≃ₐ[Ω] Fin (Module.finrank K E) → Ω) := by
  let e := genericEquiv K E R T d hk he
  obtain ⟨_,hf,hs⟩ := finite_separable_generic_fiber K E R T d hk he
  let _ := Algebra.FormallyEtale.of_isSeparable K E
  let _ := Algebra.FormallyEtale.of_equiv e.symm
  obtain ⟨n, ⟨u⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun Ω (Ω ⊗[K] (K ⊗[R] T))
  have hr := u.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, e.toLinearEquiv.finrank_eq, Module.finrank_pi,
      Fintype.card_fin] at hr
  exact ⟨e.toMulEquiv.isField (Field.toIsField E),
    Algebra.FormallyUnramified.isReduced_of_field Ω _, hr.symm ▸ ⟨u⟩⟩

section Spread
variable [IsDomain R] [IsDomain T]

/- A nonzero element on the source becomes invertible after shrinking
only the base. This keeps the full inverse image of our final open. -/
omit [CharZero K] [CharZero E] [Algebra.FiniteType R T] [IsDomain T] in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem denominator [Algebra.IsAlgebraic K E] (x : T) (hx : x ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ x ∣ algebraMap R T r := by
  obtain ⟨v,hv⟩ := comparison_surjective K E R T ((algebraMap T E x)⁻¹)
  obtain ⟨⟨y,s⟩,hs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid T R⁰) v
  obtain ⟨r,hr,hr'⟩ := s.property
  refine ⟨r, nonZeroDivisors.ne_zero hr, y, ?_⟩
  apply IsFractionRing.injective T E
  have h := congrArg (comparison K E R T) hs
  change comparison K E R T (v * ((1 : K) ⊗ₜ[R] (s : T))) =
    comparison K E R T ((1 : K) ⊗ₜ[R] y) at h
  rw [map_mul, hv, comparison_t, comparison_t, ← hr'] at h
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective T E)).mpr hx
  rw [map_mul, ← h, mul_inv_cancel_left₀ hne]

omit [CharZero K] [CharZero E] [Algebra.FiniteType R T] [IsDomain R] in
theorem etale_target [Algebra.FinitePresentation R T] [Algebra.IsSeparable K E] :
    ∃ f : T, f ≠ 0 ∧ Algebra.Etale R (Localization.Away f) := by
  let _ : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization R⁰
  let _ := Algebra.FormallyEtale.of_isSeparable K E
  let _ := Algebra.FormallyEtale.comp R K E
  let _ : IsLocalization (⊥ : Ideal T).primeCompl E := by
    rw [show (⊥ : Ideal T).primeCompl = T⁰ by
      ext t
      simp [Ideal.mem_primeCompl_iff, mem_nonZeroDivisors_iff_ne_zero]]
    infer_instance
  let e := IsLocalization.algEquiv (⊥ : Ideal T).primeCompl E
    (Localization.AtPrime (⊥ : Ideal T))
  let _ : Algebra.IsEtaleAt R (⊥ : Ideal T) :=
    Algebra.FormallyEtale.of_equiv (e.restrictScalars R)
  exact Algebra.exists_etale_of_isEtaleAt (R := R) (⊥ : Ideal T)

omit [CharZero K] [CharZero E] [Algebra.FiniteType R T] [IsDomain T] in
theorem scaled_integrality [Algebra.IsAlgebraic K E] (x : T) :
    ∃ r : R, r ≠ 0 ∧ IsIntegral R (r • x) := by
  obtain ⟨r,hr⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰
    (algebraMap T E x) (Algebra.IsAlgebraic.isAlgebraic (R := K) _).isIntegral
  refine ⟨r, nonZeroDivisors.ne_zero r.property, ?_⟩
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R T E)
    (IsFractionRing.injective T E)).mp
  rw [map_smul]
  exact hr


omit [IsDomain R] [IsDomain T] in
theorem finite_shrink (g : R) (s : Finset T)
    (hs : Algebra.adjoin R (s : Set T) = ⊤)
    (hr : ∀ x ∈ s, ∃ r : R, r ∣ g ∧ IsIntegral R (r • x)) :
    Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] T) := by
  let L := Localization.Away g
  let j : T →ₐ[R] (L ⊗[R] T) := Algebra.TensorProduct.includeRight
  have hj (x : T) : IsIntegral L (j x) := by
    have h : x ∈ Algebra.adjoin R (s : Set T) := by rw [hs]; trivial
    induction h using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨r,hd,hi⟩ := hr y hy
      have hu : IsUnit (algebraMap R L r) := IsLocalization.Away.isUnit_of_dvd g hd
      have hm : IsIntegral L (j (r • y)) := (hi.map j).tower_top
      rw [map_smul, ← IsScalarTower.algebraMap_smul L] at hm
      have hh := hm.smul (↑(hu.unit⁻¹) : L)
      have hc : (↑(hu.unit⁻¹) : L) * algebraMap R L r = 1 := Units.inv_mul hu.unit
      rw [smul_smul, hc, one_smul] at hh
      exact hh
    | algebraMap r =>
      rw [j.commutes]
      exact IsIntegral.tower_top isIntegral_algebraMap
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  have hI : Algebra.IsIntegral L (L ⊗[R] T) := by
    apply Algebra.isIntegral_def.mpr
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have h := (hj b).smul a
      simpa only [j, Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one] using h
    | add x y hx hy => exact hx.add hy
  exact Algebra.IsIntegral.finite

omit [IsDomain R] [IsDomain T] [Algebra.FiniteType R T] in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem etale_shrink [Algebra.FinitePresentation R T] (g : R) (f : T)
    [Algebra.Etale R (Localization.Away f)] (hf : f ∣ algebraMap R T g) :
    Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] T) := by
  let L := Localization.Away g
  let B := L ⊗[R] T
  have hab : PrimeSpectrum.basicOpen (algebraMap R T g) ≤ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mpr
      (Ideal.le_radical (Ideal.mem_span_singleton.mpr hf))
  let _ : Algebra.Etale R (Localization.Away (algebraMap R T g)) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp
      (Set.Subset.trans hab (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr
        (show Algebra.Etale R (Localization.Away f) from inferInstance)))
  let _ : IsLocalization (Submonoid.powers (algebraMap R T g)) B := by
    rw [← Submonoid.map_powers]
    change IsLocalization (Algebra.algebraMapSubmonoid T (Submonoid.powers g))
      (Localization.Away g ⊗[R] T)
    infer_instance
  let e := IsLocalization.algEquiv (Submonoid.powers (algebraMap R T g))
    (Localization.Away (algebraMap R T g)) B
  let _ : Algebra.Etale R B := Algebra.Etale.of_equiv (e.restrictScalars R)
  exact ⟨Algebra.FormallyEtale.localization_base (Submonoid.powers g), inferInstance⟩

include K E in
theorem finite_etale_open [Algebra.FinitePresentation R T] (d : ℕ)
    (hk : Algebra.trdeg ℚ K = d) (he : Algebra.trdeg ℚ E = d) :
    ∃ g : R, g ≠ 0 ∧ Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] T) ∧
      Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] T) := by
  classical
  let _ := algebraic_of_equal_dimension K E d hk he
  obtain ⟨_,_,hsep⟩ := finite_separable_generic_fiber K E R T d hk he
  obtain ⟨f,hf,hét⟩ := etale_target K E R T
  obtain ⟨r,hr,hfr⟩ := denominator K E R T f hf
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  choose m hm hm' using scaled_integrality K E R T
  refine ⟨r * ∏ x ∈ s, m x, mul_ne_zero hr (Finset.prod_ne_zero_iff.mpr (fun x _ => hm x)), ?_, ?_⟩
  · apply finite_shrink R T _ s hs
    intro x hx
    exact ⟨m x, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m hx) _, hm' x⟩
  · apply etale_shrink R T _ f
    rw [map_mul]
    exact dvd_mul_of_dvd_left hfr _

end Spread

end
end PolarVolumes.GenericFiber

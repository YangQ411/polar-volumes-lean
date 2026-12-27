import Mathlib.RingTheory.KrullDimension.Field
import Results.FiniteGeneration
import Results.AffineCone
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Integral

noncomputable section
namespace PolarVolumes.Toric
open AddMonoidAlgebra Algebra PrimeSpectrum
open PentagonToric (Vec)

private theorem dimension_integral (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [FaithfulSMul R A] : ringKrullDim A = ringKrullDim R := by
  have liftChain (p : LTSeries (PrimeSpectrum R)) :
      ∃ q : LTSeries (PrimeSpectrum A), q.length = p.length ∧
        q.last.asIdeal.under R = p.last.asIdeal := by
    induction p using RelSeries.inductionOn' with
    | singleton P =>
      have hb : (⊥ : Ideal A).under R = ⊥ := by
        exact (RingHom.injective_iff_ker_eq_bot (algebraMap R A)).mp
          ((faithfulSMul_iff_algebraMap_injective R A).mp inferInstance)
      obtain ⟨Q,_,hQ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
        (⊥ : Ideal A) (by rw [hb]; exact bot_le)
      exact ⟨RelSeries.singleton _ ⟨Q,hQ⟩,rfl,e⟩
    | snoc p P hp ih =>
      change p.last.asIdeal < P.asIdeal at hp
      obtain ⟨q,hq,he⟩ := ih
      obtain ⟨Q,hle,hQ,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
        q.last.asIdeal (by rw [he]; exact hp.le)
      have lt : q.last.asIdeal < Q := lt_of_le_of_ne hle (fun eq => hp.ne
        (he.symm.trans ((congrArg (Ideal.under R) eq).trans e)))
      exact ⟨q.snoc ⟨Q,hQ⟩ lt,by simp [hq],by rw [RelSeries.last_snoc,RelSeries.last_snoc]; exact e⟩
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
      (fun P Q h => Ideal.IsIntegral.under_lt_under (I := P.asIdeal) (J := Q.asIdeal) h)
  · refine iSup_le fun p => ?_
    obtain ⟨q,hq,_⟩ := liftChain p
    exact le_sSup ⟨q,by simp only [hq]⟩

theorem dimension_three (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A]
    [Algebra.FiniteType ℂ A] (ht : trdeg ℂ A = 3) : ringKrullDim A = 3 := by
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let R := MvPolynomial (Fin n) ℂ
  let _ := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ R A := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  let _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  let _ : Algebra.IsIntegral R A := ⟨hi⟩
  have h := trdeg_add_eq ℂ R (A := A)
  rw [trdeg_eq_zero (R := R),add_zero,ht] at h
  have hn : n = 3 := by
    simp [R,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype] at h
    exact_mod_cast h
  rw [dimension_integral R A]
  simp [R,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    Nat.card_eq_fintype_card,ringKrullDim_eq_zero_of_field,hn]

theorem trdeg_std : trdeg ℂ (AddMonoidAlgebra ℂ Std) = 3 := by
  have laur : trdeg ℂ (LaurentPolynomial ℂ) = 1 := by
    let _ : IsScalarTower ℂ (Polynomial ℂ) (LaurentPolynomial ℂ) :=
      IsScalarTower.of_algebraMap_eq (R := ℂ) (S := Polynomial ℂ) (A := LaurentPolynomial ℂ)
        fun r => by
          change algebraMap ℂ (LaurentPolynomial ℂ) r = Polynomial.toLaurent (Polynomial.C r)
          rw [Polynomial.toLaurent_C,LaurentPolynomial.C_eq_algebraMap]
    let _ : FaithfulSMul (Polynomial ℂ) (LaurentPolynomial ℂ) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Polynomial.toLaurent_injective
    let _ := IsLocalization.isAlgebraic (LaurentPolynomial ℂ)
      (Submonoid.powers (Polynomial.X : Polynomial ℂ))
    have h := trdeg_add_eq ℂ (Polynomial ℂ) (A := LaurentPolynomial ℂ)
    rw [trdeg_eq_zero (R := Polynomial ℂ),add_zero,Polynomial.trdeg_of_isDomain] at h
    exact h.symm
  have step (M : Type) [AddCommMonoid M] [IsDomain (AddMonoidAlgebra ℂ M)] :
      trdeg ℂ (AddMonoidAlgebra ℂ (ℕ × M)) = trdeg ℂ (AddMonoidAlgebra ℂ M) + 1 := by
    let A := AddMonoidAlgebra ℂ M
    let e : AddMonoidAlgebra ℂ (ℕ × M) ≃ₐ[ℂ] Polynomial A := curryAlgEquiv ℂ
    rw [e.trdeg_eq,← trdeg_add_eq ℂ A (A := Polynomial A),Polynomial.trdeg_of_isDomain]
  change trdeg ℂ (AddMonoidAlgebra ℂ ℤ) = 1 at laur
  rw [step,step,laur]
  norm_num

theorem algebra_dimension {ι A : Type} [Nonempty ι] [AddCancelCommMonoid A]
    [Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ A)] (h : StandardCover (ι := ι) A) :
    IsDomain (AddMonoidAlgebra ℂ A) ∧ trdeg ℂ (AddMonoidAlgebra ℂ A) = 3 ∧
      ringKrullDim (AddMonoidAlgebra ℂ A) = 3 := by
  obtain ⟨w,hf,_⟩ := h
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨f,hi,e,hs⟩ := hf i
  have hu : IsAddUnit (f (w i)) := by
    rw [e]
    exact ⟨⟨(0,0,1),(0,0,-1),by decide,by decide⟩,rfl⟩
  let R := AddMonoidAlgebra ℂ A
  let B := AddMonoidAlgebra ℂ Std
  let g := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ f
  have hg : Function.Injective g := AddMonoidAlgebra.mapDomain_injective hi
  let _ : IsDomain R := Function.Injective.isDomain g hg
  let _ := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  let _ : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hg
  let _ := monomialIsLocalization ℂ f hi (w i) hu hs
  let _ := IsLocalization.isAlgebraic B (Submonoid.powers (single (w i) (1:ℂ)))
  have ht := trdeg_add_eq ℂ R (A := B)
  rw [trdeg_eq_zero (R := R),add_zero,trdeg_std] at ht
  exact ⟨inferInstance,ht,dimension_three R ht⟩

open PentagonToric in
theorem pentagon_dimension :
    IsDomain (AddMonoidAlgebra ℂ (lattice ray)) ∧ trdeg ℂ (AddMonoidAlgebra ℂ (lattice ray)) = 3 ∧
      ringKrullDim (AddMonoidAlgebra ℂ (lattice ray)) = 3 := by
  let _ := pentagon_fg.2
  exact algebra_dimension coverP

open HexagonToric in
theorem hexagon_dimension :
    IsDomain (AddMonoidAlgebra ℂ (lattice ray)) ∧ trdeg ℂ (AddMonoidAlgebra ℂ (lattice ray)) = 3 ∧
      ringKrullDim (AddMonoidAlgebra ℂ (lattice ray)) = 3 := by
  let _ := hexagon_fg.2
  exact algebra_dimension coverH

end PolarVolumes.Toric

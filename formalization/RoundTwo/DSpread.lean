import Results.IncidenceFiber
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Smooth.Flat

/-! # Constant cardinality on the whole finite étale open -/

noncomputable section
namespace RoundTwo.DSpread
open scoped TensorProduct
variable {R T : Type} [CommRing R] [CommRing T] [IsDomain R] [Algebra R T]

theorem field_rank (R T L : Type) [CommRing R] [CommRing T] [IsDomain R] [Algebra R T]
    [Module.Finite R T] [Module.Flat R T] [Field L] [Algebra R L] :
    Module.finrank L (L ⊗[R] T) = Module.rankAtStalk T (⟨⊥,inferInstance⟩ : PrimeSpectrum R) := by
  let p : PrimeSpectrum L := ⟨⊥,inferInstance⟩
  have e := Module.rankAtStalk_baseChange (R := R) (M := T) p
  rw [Module.rankAtStalk_eq_finrank_of_free] at e
  exact e.trans (Module.rankAtStalk_eq_of_le_of_finite_of_flat T
    (show (⟨⊥,inferInstance⟩ : PrimeSpectrum R) ≤ p.comap (algebraMap R L) from
      (show (⊥ : Ideal R) ≤ _ from bot_le))).symm

theorem on_open {g : R} (hg : g ≠ 0)
    (hfin : Module.Finite (Localization.Away g) (Localization.Away g ⊗[R] T))
    (het : Algebra.Etale (Localization.Away g) (Localization.Away g ⊗[R] T))
    {L : Type} [Field L] [IsAlgClosed L] [Algebra R L] (hl : algebraMap R L g ≠ 0) :
    IsReduced (L ⊗[R] T) ∧
      Nonempty ((L ⊗[R] T) ≃ₐ[L] (Fin (Module.finrank (FractionRing R) (FractionRing R ⊗[R] T)) → L)) := by
  let K := FractionRing R
  let S := Localization.Away g
  let U := S ⊗[R] T
  let _ : IsDomain S := IsLocalization.Away.isDomain S hg
  have hk : algebraMap R K g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hg
  let _ : Algebra S K := (IsLocalization.Away.lift (S := S) g (isUnit_iff_ne_zero.mpr hk)).toAlgebra
  let _ : Algebra S L := (IsLocalization.Away.lift (S := S) g (isUnit_iff_ne_zero.mpr hl)).toAlgebra
  let _ : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq (S := S) g (isUnit_iff_ne_zero.mpr hk) x).symm
  let _ : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq (S := S) g (isUnit_iff_ne_zero.mpr hl) x).symm
  let e := Algebra.TensorProduct.cancelBaseChange R S L L T
  let f := Algebra.TensorProduct.cancelBaseChange R S K K T
  have hr : Module.finrank L (L ⊗[R] T) = Module.finrank K (K ⊗[R] T) :=
    e.toLinearEquiv.finrank_eq.symm.trans ((field_rank S U L).trans
      ((field_rank S U K).symm.trans f.toLinearEquiv.finrank_eq))
  let _ := Algebra.Etale.of_equiv e
  let _ : Module.Finite L (L ⊗[R] T) := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨n,⟨u⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun L (L ⊗[R] T)
  have eq := u.toLinearEquiv.finrank_eq
  rw [Module.finrank_pi,Fintype.card_fin,hr] at eq
  exact ⟨Algebra.FormallyUnramified.isReduced_of_field L _,eq.symm ▸ ⟨u⟩⟩

end RoundTwo.DSpread

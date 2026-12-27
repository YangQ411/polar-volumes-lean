import RoundTwo.ClearingDifferential
import Results.Dominance

/-! # The cleared incidence functor over the independent facet parameter ring -/

noncomputable section
namespace RoundTwo.Clearing

open MvPolynomial PolarVolumes.Incidence PolarVolumes.Fields RoundTwo.Cyclic

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι) (x : R × R)

variable [Algebra ℚ R]

def localized : Prop :=
  IsUnit (atPair x (N σ a o * D a)) ∧ ∀ j, atPair x (F σ a o j) = 0

def value := Ring.inverse (atPair x (D a)) * atPair x (N σ a o)

omit [Algebra ℚ R] in
private theorem unit_cancel {u z : R} (h : IsUnit u) : u * z = 0 ↔ z = 0 := by
  constructor
  · intro he
    exact h.mul_left_cancel (he.trans (mul_zero _).symm)
  · rintro rfl
    exact mul_zero _

theorem stationary (hσ : ∀ i, σ i ≠ i) (h : ∀ i, IsUnit (1 - paired (a i) x)) :
    (∀ j, atPair x (F σ a o j) = 0) ↔
    (moment σ (chart a x) Prod.fst = 0 ∧ moment σ (chart a x) Prod.snd = 0) := by
  have h₂ : IsUnit (2 : R) := by simpa using unit_nat (R := R) 2 (by decide)
  have hi (j : Fin 2) : atPair x (F σ a o j) = 0 ↔
      differential σ a x (basisPair R j) = 0 := by
    rw [← unit_cancel h₂, twice_eval_F σ a o x j hσ h, unit_cancel (((unit_D a x).mpr h).pow 2)]
  rw [← stationaryIff σ a x h]
  constructor
  · intro H
    exact ⟨(hi 0).mp (H 0), (hi 1).mp (H 1)⟩
  · intro H j
    apply (hi j).mpr
    fin_cases j
    · exact H.1
    · exact H.2

theorem localized_iff (hσ : ∀ i, σ i ≠ i) :
    localized σ a o x ↔ critical σ a x := by
  rw [localized, map_mul, IsUnit.mul_iff, unit_D, critical]
  constructor
  · rintro ⟨⟨hn, hd⟩, hf⟩
    exact ⟨hd, (unit_mass_iff σ a o x hσ hd).mpr hn, (stationary σ a o x hσ hd).mp hf⟩
  · rintro ⟨hd, hm, hf⟩
    exact ⟨⟨(unit_mass_iff σ a o x hσ hd).mp hm, hd⟩, (stationary σ a o x hσ hd).mpr hf⟩

def points (hσ : ∀ i, σ i ≠ i) (R : Type) [CommRing R] [Algebra ℚ R] :
    (Coord σ ℚ →ₐ[ℚ] R) ≃ {z : (ι → R × R) × R × R // localized σ z.1 o z.2} :=
  (criticalPoints σ ℚ R).trans (Equiv.subtypeEquivRight fun z =>
    (localized_iff σ z.1 o z.2 hσ).symm)

theorem points_base (hσ : ∀ i, σ i ≠ i) (h : localized σ a o x) :
    ((points σ o hσ R).symm ⟨(a,x),h⟩).comp (projection σ) = tupleEval ℚ a :=
  base_change σ a x ((localized_iff σ a o x hσ).mp h)

variable {S : Type} [CommRing S] [Algebra ℚ S] (g : R →ₐ[ℚ] S)

theorem map_localized (hσ : ∀ i, σ i ≠ i) (h : localized σ a o x) :
    localized σ (mapPair g ∘ a) o (mapPair g x) :=
  (localized_iff σ _ o _ hσ).mpr
    (map_critical σ g a x ((localized_iff σ a o x hσ).mp h))

theorem points_natural (hσ : ∀ i, σ i ≠ i) (h : localized σ a o x) :
    (points σ o hσ S).symm ⟨(mapPair g ∘ a, mapPair g x),map_localized σ a o x g hσ h⟩ =
      g.comp ((points σ o hσ R).symm ⟨(a,x),h⟩) :=
  natural σ g a x ((localized_iff σ a o x hσ).mp h)

theorem value_natural (hσ : ∀ i, σ i ≠ i) (h : localized σ a o x) :
    g (value σ a o x) = value σ (mapPair g ∘ a) o (mapPair g x) := by
  have h₀ := (localized_iff σ a o x hσ).mp h
  have h₁ := map_critical σ g a x h₀
  rw [value, value, ← signed_quotient σ a o x hσ ((unit_D a x).mpr h₀.1),
    ← signed_quotient σ _ o _ hσ ((unit_D _ _).mpr h₁.1)]
  have hc : chart (mapPair g ∘ a) (mapPair g x) = fun i => mapPair g (chart a x i) :=
    funext fun i => (chart_map σ g a x h₀ i).symm
  rw [signed, signed, hc]
  simp only [half, g.commutes, twiceArea, PolarVolumes.Fields.det,
    mapPair, map_mul, map_sub, map_sum]

theorem critical_nonzero [Nontrivial R] (hσ : ∀ i, σ i ≠ i) (h : critical σ a x) :
    atPair x (N σ a o * D a) ≠ 0 ∧ atPair x (N σ a o) ≠ 0 ∧ atPair x (D a) ≠ 0 :=
  ⟨((localized_iff σ a o x hσ).mpr h).1.ne_zero,
    ((unit_mass_iff σ a o x hσ h.1).mp h.2.1).ne_zero, ((unit_D a x).mpr h.1).ne_zero⟩

theorem value_field {K : Type} [Field K] [Algebra ℚ K] (b : ι → K × K) (y : K × K)
    (hσ : ∀ i, σ i ≠ i) (h : critical σ b y) :
    value σ b o y = twiceArea σ (chart b y) / 2 := by
  rw [value, ← signed_quotient σ b o y hσ ((unit_D b y).mpr h.1)]
  have h₂ : IsUnit (2 : K) := by simpa using unit_nat (R := K) 2 (by decide)
  rw [signed, eq_div_iff h₂.ne_zero, mul_comm _ (2 : K), ← mul_assoc, two_half, one_mul]

theorem localized_generic (hσ : ∀ i, σ i ≠ i) :
    localized σ (genericPt σ).val.1 o (genericPt σ).val.2 :=
  (localized_iff σ _ o _ hσ).mpr (genericPt σ).property

theorem coordinates (hσ : ∀ i, σ i ≠ i) (h : localized σ a o x) :
    let j := (points σ o hσ R).symm ⟨(a,x),h⟩
    mapPair j ∘ (genericPt σ).val.1 = a ∧ mapPair j (genericPt σ).val.2 = x := by
  intro j
  have hn := points_natural σ _ o _ j hσ (localized_generic σ o hσ)
  have hi : (points σ o hσ (Coord σ ℚ)).symm
      ⟨((genericPt σ).val.1, (genericPt σ).val.2), localized_generic σ o hσ⟩ =
      AlgHom.id ℚ _ := (criticalPoints σ ℚ (Coord σ ℚ)).symm_apply_apply _
  rw [hi,AlgHom.comp_id] at hn
  have he := (points σ o hσ R).symm.injective
    (show _ = (points σ o hσ R).symm ⟨(a,x),h⟩ from hn)
  exact ⟨congrArg (fun z => z.val.1) he,congrArg (fun z => z.val.2) he⟩

end RoundTwo.Clearing

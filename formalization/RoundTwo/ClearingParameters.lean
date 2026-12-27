import RoundTwo.ClearingIncidence

/-! # Evaluating the actual universal equations over the independent parameter ring -/

noncomputable section
namespace RoundTwo.Clearing

open MvPolynomial PolarVolumes.Incidence PolarVolumes.Fields RoundTwo.Cyclic

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
  (σ : Equiv.Perm ι) (a : ι → R × R) (o : ι) (x : R × R)

variable [Algebra ℚ R]

def parameterEval : MvPolynomial (Fin 2) (Poly ℚ ι) →+* R :=
  eval₂Hom (tupleEval ℚ a).toRingHom ![x.1,x.2]

omit [DecidableEq ι] [Fintype ι] in
theorem parameterEval_map (p : MvPolynomial (Fin 2) (Poly ℚ ι)) :
    parameterEval a x p = atPair x (MvPolynomial.map (tupleEval ℚ a).toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [parameterEval, atPair]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp]
    simp [parameterEval, atPair]

omit [DecidableEq ι] [Fintype ι] in
theorem evaluate_rows : specialize (variablePair ℚ) (tupleEval ℚ a).toRingHom = a := by
  funext i
  simp [specialize, variablePair, tupleEval]

def universal : Prop :=
  IsUnit (parameterEval a x (N σ (variablePair ℚ) o * D (variablePair ℚ))) ∧
    ∀ j, parameterEval a x (F σ (variablePair ℚ) o j) = 0

theorem universal_iff : universal σ a o x ↔ localized σ a o x := by
  simp only [universal, localized, parameterEval_map, map_mul, map_N, map_D, map_F,
    evaluate_rows]

theorem universal_critical (hσ : ∀ i, σ i ≠ i) :
    universal σ a o x ↔ critical σ a x :=
  (universal_iff σ a o x).trans (localized_iff σ a o x hσ)

def universalPoints (hσ : ∀ i, σ i ≠ i) (R : Type) [CommRing R] [Algebra ℚ R] :
    (Coord σ ℚ →ₐ[ℚ] R) ≃ {z : (ι → R × R) × R × R // universal σ z.1 o z.2} :=
  (points σ o hσ R).trans (Equiv.subtypeEquivRight fun z =>
    (universal_iff σ z.1 o z.2).symm)

theorem universal_base (hσ : ∀ i, σ i ≠ i) (h : universal σ a o x) :
    ((universalPoints σ o hσ R).symm ⟨(a,x),h⟩).comp (projection σ) = tupleEval ℚ a :=
  points_base σ a o x hσ ((universal_iff σ a o x).mp h)

variable {S : Type} [CommRing S] [Algebra ℚ S] (g : R →ₐ[ℚ] S)

theorem map_universal (hσ : ∀ i, σ i ≠ i) (h : universal σ a o x) :
    universal σ (mapPair g ∘ a) o (mapPair g x) :=
  (universal_iff σ _ o _).mpr
    (map_localized σ a o x g hσ ((universal_iff σ a o x).mp h))

theorem universal_natural (hσ : ∀ i, σ i ≠ i) (h : universal σ a o x) :
    (universalPoints σ o hσ S).symm ⟨(mapPair g ∘ a, mapPair g x),map_universal σ a o x g hσ h⟩ =
      g.comp ((universalPoints σ o hσ R).symm ⟨(a,x),h⟩) :=
  points_natural σ a o x g hσ ((universal_iff σ a o x).mp h)

end RoundTwo.Clearing

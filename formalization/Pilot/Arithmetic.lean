import RoundTwo.DBase
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Data.Int.ModEq
import POLY.Irreducibility.Hilbert

/-! Arithmetic specialization on an entire congruence class of normalized facet labels. -/

namespace Pilot

open RoundTwo.Gen

/-- The actual two-coordinate labels of the historical parameter ring. -/
noncomputable def labels (k : ℕ) : Index k × Bool ≃ Fin (2 * (k + 3)) :=
  Fintype.equivFinOfCardEq (by simp [Index, Nat.mul_comm])

private theorem prepare (k : ℕ) (F : Polynomial (Params k)) (hp : F.IsPrimitive)
    (hd : 0 < F.natDegree) (hi : Irreducible (F.map (algebraMap (Params k) (K k))))
    (g : Params k) (hg : g ≠ 0) {m : ℕ} (e : Index k × Bool ≃ Fin m) :
    let ρ := (MvPolynomial.renameEquiv ℚ e).toRingEquiv
    Irreducible (F.map (ρ : Params k →+* MvPolynomial (Fin m) ℚ)) ∧
    0 < (F.map (ρ : Params k →+* MvPolynomial (Fin m) ℚ)).natDegree ∧
    ρ (g * F.leadingCoeff) ≠ 0 := by
  intro ρ
  have hF := (hp.irreducible_iff_irreducible_map_fraction_map (K := K k)).2 hi
  refine ⟨?_, ?_, ?_⟩
  · rw [← Polynomial.mapEquiv_apply, MulEquiv.irreducible_iff]
    exact hF
  · rw [Polynomial.natDegree_map_eq_of_injective (f := (ρ : Params k →+* MvPolynomial (Fin m) ℚ)) ρ.injective]
    exact hd
  · exact (map_ne_zero_iff ρ ρ.injective).2
      (mul_ne_zero hg (Polynomial.leadingCoeff_ne_zero.mpr hF.ne_zero))

/-- Pull a whole class back along the inverse coordinate map, retaining all conditions. -/
private theorem pullback (k : ℕ) (F : Polynomial (Params k)) (g : Params k)
    {m : ℕ} (e : Index k × Bool ≃ Fin m) (a : ℕ) (b : Fin m → ℤ)
    (good : let ρ := (MvPolynomial.renameEquiv ℚ e).toRingEquiv
            ∀ t : Fin m → ℤ, (∀ i, t i ≡ b i [ZMOD a]) →
              MvPolynomial.eval (fun i => (t i : ℚ)) (ρ (g * F.leadingCoeff)) ≠ 0 ∧
              Irreducible ((F.map (ρ : Params k →+* MvPolynomial (Fin m) ℚ)).map
                (MvPolynomial.eval fun i => (t i : ℚ)))) :
    ∀ t : Index k × Bool → ℤ, (∀ i, t i ≡ b (e i) [ZMOD a]) →
      MvPolynomial.eval (fun i => (t i : ℚ)) g ≠ 0 ∧
      (F.map (MvPolynomial.eval fun i => (t i : ℚ))).natDegree = F.natDegree ∧
      Irreducible (F.map (MvPolynomial.eval fun i => (t i : ℚ))) := by
  intro t ht
  let u : Fin m → ℤ := fun i => t (e.symm i)
  have hu : ∀ i, u i ≡ b i [ZMOD a] := fun i => by simpa [u] using ht (e.symm i)
  let ρ := (MvPolynomial.renameEquiv ℚ e).toRingEquiv
  let v := MvPolynomial.eval (fun i => (u i : ℚ))
  let w := MvPolynomial.eval (fun i => (t i : ℚ))
  have hw : v.comp (ρ : Params k →+* MvPolynomial (Fin m) ℚ) = w := by
    apply RingHom.ext
    intro p
    change MvPolynomial.eval (fun i => (u i : ℚ)) (MvPolynomial.rename e p) = _
    rw [MvPolynomial.eval_rename]
    simp [Function.comp_def, u, w]
  obtain ⟨hne, hirr⟩ := good u hu
  change (v.comp (ρ : Params k →+* MvPolynomial (Fin m) ℚ)) (g * F.leadingCoeff) ≠ 0 at hne
  rw [hw, map_mul] at hne
  change Irreducible ((F.map (ρ : Params k →+* MvPolynomial (Fin m) ℚ)).map v) at hirr
  rw [Polynomial.map_map, hw] at hirr
  exact ⟨left_ne_zero_of_mul hne,
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero w (right_ne_zero_of_mul hne), hirr⟩

/-- Simultaneous arithmetic specialization for all actual facet labels.  The modulus is
uniform across coordinates.  Nothing is assumed about rational specializations of F. -/
theorem progression (k : ℕ) (F : Polynomial (Params k)) (hp : F.IsPrimitive)
    (hd : 0 < F.natDegree) (hi : Irreducible (F.map (algebraMap (Params k) (K k))))
    (g : Params k) (hg : g ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ ∃ b : Index k × Bool → ℤ,
      ∀ t : Index k × Bool → ℤ, (∀ i, t i ≡ b i [ZMOD a]) →
        MvPolynomial.eval (fun i => (t i : ℚ)) g ≠ 0 ∧
        (F.map (MvPolynomial.eval fun i => (t i : ℚ))).natDegree = F.natDegree ∧
        Irreducible (F.map (MvPolynomial.eval fun i => (t i : ℚ))) := by
  obtain ⟨hF, hdF, hG⟩ := prepare k F hp hd hi g hg (labels k)
  -- Refine twice: unrelated existential progressions need not intersect.
  obtain ⟨a, ha, b, h⟩ :=
    ((POLY.MvPolynomial.holdsOnSubprogressions_eval_ne_zero hG).and
      (POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map_eval hF hdF)).holdsOnProgression
  exact ⟨a, ha, fun i => b (labels k i), pullback k F g (labels k) a b h⟩

end Pilot

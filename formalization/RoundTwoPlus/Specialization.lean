import RoundTwoPlus.Scalar
import Pilot.Chamber

/-! Arithmetic specialization with a fixed scalar polynomial and arbitrary exclusion. -/
noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen PolarVolumes.Incidence Polynomial IntermediateField

def fiberPolynomial (k : ℕ) (F : Polynomial (Params k)) (q : Index k → ℚ × ℚ) :=
  F.map (tupleEval ℚ q).toRingHom

/-- The field L and the point above q may be chosen after the rational rows. -/
structure Good (k : ℕ) (F : Polynomial (Params k)) (g : Params k)
    (q : Index k → ℚ × ℚ) : Prop where
  strict : (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) ∈ strictRows (σ k)
  avoids : tupleEval ℚ q g ≠ 0
  lead : tupleEval ℚ q F.leadingCoeff ≠ 0
  degree : (fiberPolynomial k F q).natDegree = budget (k+3)
  irreducible : Irreducible (fiberPolynomial k F q)
  valid : ∀ {L : Type} [Field L] [CharZero L] (x : L × L),
    let a : Index k → L × L := fun i => (((q i).1 : L), ((q i).2 : L))
    Clearing.localized (σ k) a 0 x →
    aeval (Clearing.value (σ k) a 0 x) (fiberPolynomial k F q) = 0

theorem specialize (k : ℕ) :
    ∃ F : Polynomial (Params k), Relation k F ∧
      ∀ g : Params k, g ≠ 0 → ∃ q : Index k → ℚ × ℚ, Good k F g q := by
  obtain ⟨F, h⟩ := scalar k
  refine ⟨F,h,?_⟩
  intro g hg
  obtain ⟨q,hq,hgq,hd,hi⟩ :=
    Pilot.chamber_tuple k F h.primitive h.positive h.irreducible g hg
  have hl := (natDegree_map_eq_iff.mp hd).resolve_right h.positive.ne'
  refine ⟨q, hq, hgq, hl, hd.trans h.degree, hi, ?_⟩
  intro L _ _ x a hx
  exact specializedEvaluate k F h.identity q x hx

theorem rootDegree (k : ℕ) (p : Polynomial ℚ) (hi : Irreducible p)
    (hd : p.natDegree = budget (k+3)) {L : Type*} [Field L] [CharZero L]
    (y : L) (hz : aeval y p = 0) :
    IsAlgebraic ℚ y ∧ Module.finrank ℚ ℚ⟮y⟯ = budget (k+3) := by
  have ha : IsAlgebraic ℚ y := ⟨p, hi.ne_zero, hz⟩
  refine ⟨ha,?_⟩
  rw [IntermediateField.adjoin.finrank ha.isIntegral, ← minpoly.eq_of_irreducible hi hz,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),hd]

end RoundTwoPlus

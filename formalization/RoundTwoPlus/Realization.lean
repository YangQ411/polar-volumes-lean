import RoundTwoPlus.Domain
import RoundTwoPlus.Specialization

/-! Rational primal vertices and the actual minimum for a successful specialization. -/

noncomputable section
namespace RoundTwoPlus

open RoundTwo RoundTwo.Gen RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence
open IntermediateField

/-- Solve the two tight rational support equations, in positive cyclic order. -/
theorem rationalIntersection (a b : ℚ × ℚ) (x : Plane)
    (hd : 0 < (a.1 : ℝ) * b.2 - (a.2 : ℝ) * b.1)
    (ha : (a.1 : ℝ) * x 0 + (a.2 : ℝ) * x 1 = 1)
    (hb : (b.1 : ℝ) * x 0 + (b.2 : ℝ) * x 1 = 1) : RationalPoint x := by
  intro j
  fin_cases j
  · refine ⟨(b.2 - a.2) / (a.1 * b.2 - a.2 * b.1), ?_⟩
    push_cast
    rw [div_eq_iff hd.ne']
    linear_combination (a.2 : ℝ) * hb - (b.2 : ℝ) * ha
  · refine ⟨(a.1 - b.1) / (a.1 * b.2 - a.2 * b.1), ?_⟩
    push_cast
    rw [div_eq_iff hd.ne']
    linear_combination (b.1 : ℝ) * ha - (a.1 : ℝ) * hb

/-- At vertex i the two rows are the predecessor and i, including at i = 0. -/
theorem rationalVertices (k : ℕ) (q : Index k → ℚ × ℚ) (P : Fan (Index k))
    (hs : rowCast k q ∈ strictRows (σ k)) (ho : 0 ∈ interior P.body)
    (hr : facets P 0 = rowCast k q)
    (ht : ∀ i j, P.slack j (P.p i) = 0 ↔ i = j ∨ i = σ k j) :
    ∀ i, RationalPoint (P.p i) := by
  intro i
  have tight (j : Index k) (hj : i = j ∨ i = σ k j) :
      paired (rowCast k q j) (xy (P.p i)) = 1 := by
    have he := normalizedGap P 0 (P.p i) ho j
    rw [hr, sub_zero, (ht i j).mpr hj, zero_div] at he
    exact (sub_eq_zero.mp he).symm
  let j := (σ k).symm i
  have hij : σ k j = i := (σ k).apply_symm_apply i
  have hd := hs.1 j
  rw [hij] at hd
  exact rationalIntersection (q j) (q i) (P.p i) hd
    (tight j (.inr hij.symm)) (tight i (.inl rfl))

/-- The true interior minimizer supplies the root for this very tuple and polynomial. -/
theorem realizeMinimum (k : ℕ) (F : Polynomial (Params k)) (g : Params k)
    (q : Index k → ℚ × ℚ) (_hF : Relation k F) (_hg : g ≠ 0) (hq : Good k F g q) :
    ∃ P : Fan (Index k), Realizes k q P ∧ EReal.MinimumOn (rowCast k q) P 0 ∧
      ∃ z ∈ interior P.body, IsMinOn P.polarArea (interior P.body) z ∧
        EReal.AtMinimum (rowCast k q) P 0 z ∧
        Polynomial.aeval (P.polarArea z) (fiberPolynomial k F q) = 0 ∧
        IsAlgebraic ℚ (P.polarArea z) ∧
        Module.finrank ℚ ℚ⟮P.polarArea z⟯ = budget (k+3) := by
  obtain ⟨P, hn, ho, hr, he, hp, ht, H⟩ := (EReal.real k).strict (rowCast k q) hq.strict
  have hrat := rationalVertices k q P hq.strict ho hr ht
  obtain ⟨z, ⟨hz, hm⟩, _⟩ := H.unique
  have hmin := H.at_min z hz hm
  have root : Polynomial.aeval (P.polarArea z) (fiberPolynomial k F q) = 0 := by
    rw [← hmin.value]
    exact hq.valid (xy (z - 0)) hmin.valid
  exact ⟨P, ⟨hq.strict, hn, ho, hr, he, hp, ht, hrat⟩, H, z, hz, hm, hmin, root,
    rootDegree k _ hq.irreducible hq.degree _ root⟩

end RoundTwoPlus

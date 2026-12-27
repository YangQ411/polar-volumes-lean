import Pilot.Chamber
import Consumer.Controls

/-! End-to-end tests using only the public specialization interfaces. -/
namespace Consumer
open Polynomial RoundTwo.Gen PolarVolumes.Incidence

/-- A coordinate change followed by integer evaluation is exactly the historical row map. -/
theorem labelRoundTrip (k : ℕ) (t : Ix k → ℤ) (p : Params k) :
    MvPolynomial.eval (fun j => (t ((Pilot.labels k).symm j) : ℚ))
      (MvPolynomial.rename (Pilot.labels k) p) =
      tupleEval ℚ (fun i : Index k => ((t (i,false) : ℚ), (t (i,true) : ℚ))) p := by
  rw [MvPolynomial.eval_rename]
  simpa [Function.comp_def] using congrArg (fun f : Params k →+* ℚ => f p) (Pilot.eval_rows k t).symm

/-- Smallest chamber and degree one with variable leading coefficient and separate exclusion. -/
theorem triangle :
    ∃ t : Ix 0 → ℤ,
      (fun i => ((t (i,false) : ℝ), (t (i,true) : ℝ))) ∈ strictRows (σ 0) ∧
      t (0,true) ≠ 0 ∧
      ((linearTest (k := 0) (0,false)).map (MvPolynomial.eval fun i => (t i : ℚ))).natDegree = 1 ∧
      Irreducible ((linearTest (k := 0) (0,false)).map
        (MvPolynomial.eval fun i => (t i : ℚ))) := by
  obtain ⟨hp, hd, _, hi⟩ := linearFacts (k := 0) (0,false)
  obtain ⟨t, ht, hv, hdeg, hirr⟩ :=
    Pilot.chamber 0 _ hp (by rw [hd]; decide) hi _ (MvPolynomial.X_ne_zero (0,true))
  exact ⟨t, ht, by simpa using hv, hdeg.trans hd, hirr⟩

/-- Six rows. Exercise the scalar incidence application with an irreducible quadratic. -/
theorem hexagon :
    ∃ q : Index 3 → ℚ × ℚ,
      (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) ∈ strictRows (σ 3) ∧
      (q 0).2 ≠ 0 ∧ Irreducible ((X : Polynomial ℚ)^2 - C (q 0).1) := by
  obtain ⟨hp, hd, hi⟩ := squareFacts (k := 3) (0,false)
  obtain ⟨q, hq, hv, _, hirr⟩ :=
    Pilot.chamber_tuple 3 _ hp (by rw [hd]; decide) hi _ (MvPolynomial.X_ne_zero (0,true))
  refine ⟨q,hq,?_,?_⟩
  · simpa [tupleEval] using hv
  · simpa [squareTest, Polynomial.map_sub, Polynomial.map_pow, tupleEval] using hirr

/-- Positive counterpart to control E. One class excludes a zero and every rational square
simultaneously. The conclusion is uniform over all tuples satisfying all coordinate congruences. -/
theorem simultaneous (k : ℕ) (i j : Ix k) :
    ∃ a : ℕ, 1 ≤ a ∧ ∃ b : Ix k → ℤ,
      ∀ t : Ix k → ℤ, (∀ l, t l ≡ b l [ZMOD a]) →
        t j ≠ 0 ∧ ∀ s : ℚ, (t i : ℚ) ≠ s ^ 2 := by
  obtain ⟨hp, hd, hi⟩ := squareFacts i
  obtain ⟨a, ha, b, good⟩ := Pilot.progression k _ hp
    (by rw [hd]; decide) hi _ (MvPolynomial.X_ne_zero j)
  refine ⟨a, ha, b, ?_⟩
  intro t ht
  obtain ⟨hv, _, hirr⟩ := good t ht
  refine ⟨by simpa using hv, ?_⟩
  intro s hs
  apply splitSquare i s
  simpa [squareTest, Polynomial.map_sub, Polynomial.map_pow, hs] using hirr

end Consumer

import RoundTwo.EReal
import RoundTwo.CData

/-! Registered domains and common realization interface.
No attainment, scaling or density result is asserted in this module. -/
noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen PolarVolumes.Incidence PolarVolumes.Area IntermediateField

/-- Finite integral generating sets allow redundant points. Size counts extremes. -/
def latticeDegrees (n : ℕ) : Set ℕ :=
  {d | ∃ s : Set Plane, s.Finite ∧ (∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i) ∧
    (interior (convexHull ℝ s)).Nonempty ∧
    Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ) ∧
    ∃ z ∈ interior (convexHull ℝ s), IsMinOn (Minimum.area (convexHull ℝ s))
      (interior (convexHull ℝ s)) z ∧
      Module.finrank ℚ ℚ⟮Minimum.area (convexHull ℝ s) z⟯ = d}

/-- Rational row tuples are tested in the real product topology. -/
def rowCast (k : ℕ) (q : Index k → ℚ × ℚ) : Index k → ℝ × ℝ :=
  fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))

def admissibleRows (k : ℕ) : Set (Index k → ℚ × ℚ) :=
  {q | rowCast k q ∈ strictRows (σ k)}

open RoundTwo.Polygon

/-- A genuine normalized rational polygon with its specified cyclic fan. -/
structure Realizes (k : ℕ) (q : Index k → ℚ × ℚ) (P : Fan (Index k)) : Prop where
  strict : q ∈ admissibleRows k
  next : P.next = σ k
  zero : 0 ∈ interior P.body
  rows : facets P 0 = rowCast k q
  extreme : Set.range P.p = P.body.extremePoints ℝ
  edge : ∀ i, Edge P.p i (σ k i)
  tight : ∀ i j, P.slack j (P.p i) = 0 ↔ i = j ∨ i = σ k j
  rational : ∀ i, RationalPoint (P.p i)

def divideRows (k : ℕ) (q : Index k → ℚ × ℚ) (r : ℚ) : Index k → ℚ × ℚ :=
  fun i => ((q i).1 / r, (q i).2 / r)

variable {k : ℕ} {q : Index k → ℚ × ℚ} {P : Fan (Index k)}

theorem Realizes.count (h : Realizes k q P) :
    Nonempty (Fin (k+3) ≃ P.body.extremePoints ℝ) := by
  rw [← h.extreme]
  exact ⟨Equiv.ofInjective P.p P.inj⟩

theorem Realizes.compact (_h : Realizes k q P) : IsCompact P.body :=
  (Set.finite_range P.p).isCompact_convexHull ℝ

theorem Realizes.minimum (h : Realizes k q P) : EReal.MinimumOn (rowCast k q) P 0 := by
  rw [← h.rows]
  exact EReal.on_fan P h.next 0 h.zero

end RoundTwoPlus

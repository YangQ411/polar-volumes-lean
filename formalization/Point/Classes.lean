import Sharp.Maximum

/-! Polygon domains retained from the scalar-degree problem. -/
noncomputable section
namespace RoundFour
open PolarVolumes.Area RoundTwo RoundTwo.Polygon Set

/-- A finite rational generating set may contain redundant points.
Only extreme points are counted. -/
def rationalClass (n : ℕ) (P : Set Plane) : Prop :=
  ∃ s : Set Plane, P = convexHull ℝ s ∧ s.Finite ∧ (∀ x ∈ s, RationalPoint x) ∧
    (interior P).Nonempty ∧ Nonempty (Fin n ≃ P.extremePoints ℝ)

/-- Polygon part of the historical predicate in `RoundTwoPlus.latticeDegrees`. -/
def integralClass (n : ℕ) (P : Set Plane) : Prop :=
  ∃ s : Set Plane, P = convexHull ℝ s ∧ s.Finite ∧
    (∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i) ∧
    (interior P).Nonempty ∧ Nonempty (Fin n ≃ P.extremePoints ℝ)

variable {n : ℕ} {P : Set Plane}

theorem integral_rational (h : integralClass n P) : rationalClass n P := by
  obtain ⟨s,rfl,hs,hi,hd,hc⟩ := h
  refine ⟨s,rfl,hs,?_,hd,hc⟩
  intro x hx i
  obtain ⟨a,ha⟩ := hi x hx i
  exact ⟨(a : ℚ), by simpa using ha⟩

theorem sharp_integral {u : Bool} (h : Sharp.InClass n u P) : integralClass n P := by
  obtain ⟨p,rfl,hp,_⟩ := h
  refine ⟨range (Sharp.castV ∘ p),rfl,finite_range _,?_,hp.inside,?_⟩
  · rintro _ ⟨j,rfl⟩ i
    fin_cases i
    · exact ⟨(p j).1,rfl⟩
    · exact ⟨(p j).2,rfl⟩
  · rw [← hp.extreme]
    exact ⟨Equiv.ofInjective _ hp.inj⟩

theorem unit_primitive (h : Sharp.InClass n true P) : Sharp.InClass n false P := by
  obtain ⟨p,hp,g,_⟩ := h
  exact ⟨p,hp,g,by simp⟩

end RoundFour

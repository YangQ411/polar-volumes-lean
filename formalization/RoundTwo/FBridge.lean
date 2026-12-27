import RoundTwo.Link
import RoundTwo.FLog
import RoundTwo.FChange

/-! # Smooth toric coordinate presentation of the registered application -/
noncomputable section
open Set MeasureTheory PolarVolumes.Area
namespace RoundTwo.Link
open FC FG Polygon

variable {L : Type} [MeasurableSpace L] {P : Set Plane} {x : Plane}
  {ν : Measure L} {μ : Measure (ℝ × L)} {n : ℕ} {s : Set Plane}

/-- Complement of the open complex orbit in the punctured cone. -/
def lowerOrbits (b : PolarOrbit L P x) : Set (ℝ × L) :=
  {p | 0 < p.1 ∧ ¬∃ t u, b.act u (b.realPart t) = p}

omit [MeasurableSpace L] in
theorem lower_eq (b : PolarOrbit L P x) :
    lowerOrbits b = exceptional b.toOrbits := by
  ext p
  change (0 < p.1 ∧ ¬∃ t u, b.act u (b.realPart t) = p) ↔
    0 < p.1 ∧ b.toContact.mom p ∈ frontier (cone P)
  constructor
  · rintro ⟨hp,hn⟩
    exact ⟨hp,subset_closure (b.into p hp),fun h => hn (log_polar b p hp h)⟩
  · rintro ⟨hp,_,hn⟩
    refine ⟨hp,?_⟩
    rintro ⟨t,u,rfl⟩
    apply hn
    rw [b.invariant,← log_image b.potential]
    exact ⟨t,rfl⟩

/-- Start with the real positive subgroup in the open complex orbit,
ordinary lower orbit charts, and local metric tensors in product and
regular coordinates. Neither a cone mass nor a degree is part of the input. -/
def ofPolar (b : PolarOrbit L P x) (h : Angular μ b.toOrbits)
    (d : Strata μ (lowerOrbits b)) (r : Radial ν μ) : Geometry P x ν μ :=
  ⟨b.toOrbits,h,(lower_eq b) ▸ d,r⟩

theorem fromPolar (hs : s.Finite) (hl : ∀ p ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = p i)
    (hn : 3 ≤ n) (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ))
    (hx : x ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) x)
    (b : PolarOrbit L (convexHull ℝ s) x) (h : Angular μ b.toOrbits)
    (d : Strata μ (lowerOrbits b)) (r : Radial ν μ) :
    Cut.Conclusion s n ∧ Identities (convexHull ℝ s) x ν μ ∧
    Arithmetic (convexHull ℝ s) x n ν := by
  refine R9b_LINK hs ?_ hn count hx hm (ofPolar b h d r)
  intro p hp i
  obtain ⟨a,hp'⟩ := hl p hp i
  exact ⟨(a : ℚ),by simpa using hp'⟩

end RoundTwo.Link

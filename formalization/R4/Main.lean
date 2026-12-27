import R4.Polygon
import R4.Valid

noncomputable section
namespace RoundFour
open RoundTwo RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence

/-- The entire valid critical algebra of each rational polygon is finite
dimensional and satisfies the Round Two budget. Every positive ordering
of the extreme vertices and every rational interior origin are allowed. -/
theorem polygon_bound {n : ℕ} {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    Nonempty (VertexCycle n (convexHull ℝ s)) ∧
    (∃ b ∈ interior (convexHull ℝ s), RationalPoint b) ∧
    ∀ T : VertexCycle n (convexHull ℝ s),
      ∀ b ∈ interior (convexHull ℝ s), RationalPoint b →
        (∃ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b) ∧
        ∀ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b →
          (∀ z ∈ interior (convexHull ℝ s),
            evalAt (xy (z-b)) (Cyclic.D P.a) ≠ 0 ∧
            Minimum.area (convexHull ℝ s) z =
              evalAt (xy (z-b)) (Cyclic.N P.σ P.a P.apex) / evalAt (xy (z-b)) (Cyclic.D P.a)) ∧
          FiniteDimensional ℚ (Valid P) ∧ Module.finrank ℚ (Valid P) ≤ budget n := by
  refine ⟨cycle_exists hs hq hn count, Minimum.rational_interior hd, ?_⟩
  intro T b hb hr
  refine ⟨T.normalize b hb hr, ?_⟩
  intro P ea
  exact ⟨T.area b hb P ea, valid_bound P⟩

end RoundFour

import RoundTwo.BoundScalar
import RoundTwo.BoundArithmetic
import RoundTwo.Loss

noncomputable section
namespace RoundTwo.Bound
open PolarVolumes.Area RoundTwo.Polygon
variable {n : ℕ}

theorem at_stationary (P : CData n) {x : ℝ × ℝ} {v : ℝ}
    (st : Stationary P x v) : Conclusion n v := by
  obtain ⟨e,G,H,r,_⟩ := Loss.R8c_LOSS P
  let k := max (max (2*(P.m-e)) (2*n-2)) (n*(budget n+2))
  obtain ⟨c,hc,y,z,rel⟩ := Loss.relation P r (k := k)
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  exact arithmetic c hc (scalar_relation st r c rel)

/-- The finite generating set may contain redundant points. Only the number
of extreme vertices enters the bound on the ordinary minimum polar area. -/
theorem R8d_BOUND {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    (∃! z, z ∈ interior (convexHull ℝ s) ∧
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) ∧
    ∀ z ∈ interior (convexHull ℝ s),
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
        0 < Minimum.area (convexHull ℝ s) z ∧ Conclusion n (Minimum.area (convexHull ℝ s) z) := by
  obtain ⟨hu,ha⟩ := geometric hs hq hd hn count
  refine ⟨hu,?_⟩
  intro z hz hm
  obtain ⟨b,hb,q⟩ := Minimum.rational_interior hd
  obtain ⟨P,st⟩ := ha z hz hm b hb q
  exact ⟨st.pos,at_stationary P st⟩

theorem lattice {s : Set Plane} (hs : s.Finite) (hl : ∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    (∃! z, z ∈ interior (convexHull ℝ s) ∧
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) ∧
    ∀ z ∈ interior (convexHull ℝ s),
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
        0 < Minimum.area (convexHull ℝ s) z ∧ Conclusion n (Minimum.area (convexHull ℝ s) z) := by
  apply R8d_BOUND hs _ hd hn count
  intro x hx i
  obtain ⟨a,ha⟩ := hl x hx i
  exact ⟨(a : ℚ),by simpa using ha⟩

end RoundTwo.Bound

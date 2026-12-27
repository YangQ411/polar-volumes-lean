import Strengthening.Global
import Strengthening.CellsGeometry

/-! Unconditional application of global optimization and field recovery to
the measured rational hull and to every ordered admissible integral diagram. -/
noncomputable section
namespace Strengthening
open Wach RoundTwo PolarVolumes.Area Set
variable {n : ℕ} [NeZero n]

def PolygonOptimum (P : Set Plane) (q : Fin n → Pt ℚ) : Prop :=
  let p := realVertices q
  (edgeFrame q).Genuine ∧ (edgeFrame p).Genuine ∧
  range (fun i => ![(p i).1,(p i).2] : Fin n → Plane) = P.extremePoints ℝ ∧
  (∀ z : Plane, (edgeFrame p).Inside (z 0,z 1) ↔ z ∈ interior P) ∧
  (∀ z : Plane, (edgeFrame p).polarArea (z 0,z 1) = Minimum.area P z) ∧
  ∃ z ∈ interior P, IsMinOn (Minimum.area P) (interior P) z ∧
    (∀ y ∈ interior P, IsMinOn (Minimum.area P) (interior P) y → y = z) ∧
    0 < Minimum.area P z ∧
    ∀ s : ℝ, 0 < s →
      GlobalResult p s (z 0,z 1) ∧ FieldResult q s (z 0,z 1) ∧
      F p (psi p s (z 0,z 1)) = s^3 / (2 * Minimum.area P z)

theorem optimize_dictionary (P : Set Plane) (q : Fin n → Pt ℚ)
    (hq : (edgeFrame q).Genuine) (hp : (edgeFrame (realVertices q)).Genuine)
    (he : range (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
      P.extremePoints ℝ)
    (hi : ∀ z : Plane, (edgeFrame (realVertices q)).Inside (z 0,z 1) ↔ z ∈ interior P)
    (ha : ∀ z : Plane, (edgeFrame (realVertices q)).polarArea (z 0,z 1) = Minimum.area P z)
    (hmin : ∃! z, z ∈ interior P ∧ IsMinOn (Minimum.area P) (interior P) z) :
    PolygonOptimum P q := by
  obtain ⟨z,⟨hz,hm⟩,hu⟩ := hmin
  let G := edgeFrame (realVertices q)
  let x : Pt ℝ := (z 0,z 1)
  have hx : G.Inside x := (hi z).mpr hz
  have amin : IsMinOn G.polarArea {y | G.Inside y} x := by
    intro y hy
    let w : Plane := ![y.1,y.2]
    change G.polarArea (z 0,z 1) ≤ G.polarArea (w 0,w 1)
    unfold G
    rw [ha,ha]
    exact hm ((hi w).mp hy)
  have unique (y : Pt ℝ) (hy : G.Inside y)
      (h : IsMinOn G.polarArea {u | G.Inside u} y) : y = x := by
    let w : Plane := ![y.1,y.2]
    have hw : IsMinOn (Minimum.area P) (interior P) w := by
      intro u hu'
      change Minimum.area P w ≤ Minimum.area P u
      rw [← ha,← ha]
      exact h ((hi u).mpr hu')
    exact congrArg (fun w : Plane => (w 0,w 1)) (hu w ⟨(hi w).mp hy,hw⟩)
  refine ⟨hq,hp,he,hi,ha,z,hz,hm,fun y hy h => hu y ⟨hy,h⟩,?_,?_⟩
  · rw [← ha]
    exact area_positive hp hx
  · intro s hs
    obtain ⟨hg,hf,_⟩ := II2_fields q s x hp hs hx amin unique
    refine ⟨hg,hf,?_⟩
    rw [← ha]
    exact hg.2.2.2.2.1

/-- Rational hulls may have redundant generators. The cubic uses exactly
the extreme vertices in a positive cyclic order. -/
theorem global_polygon {s : Set Plane} (hs : s.Finite)
    (hq : ∀ x ∈ s, Polygon.RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    ∃ q : Fin n → Pt ℚ, PolygonOptimum (convexHull ℝ s) q := by
  obtain ⟨q,h,hp,he,hi,ha⟩ := polygon_frame hs hq hn count
  exact ⟨q,optimize_dictionary _ q h hp he hi ha (Bound.R8d_BOUND hs hq hd hn count).1⟩

def integralQ (p : Fin n → Sharp.V ℤ) (i : Fin n) : Pt ℚ := ((p i).1,(p i).2)

/-- On A_n, retain the given indexing and every edge, including the closing edge. -/
theorem global_admissible (p : Fin n → Sharp.V ℤ) (hn : 3 ≤ n)
    (hp : Sharp.Admissible p) : PolygonOptimum (Sharp.hull p) (integralQ p) := by
  let q := integralQ p
  have eq : (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
      Sharp.castV ∘ p := by
    funext i
    simp [realVertices,q,integralQ,Sharp.castV]
  obtain ⟨hq,hr⟩ := rational_genuine q hn (by rw [eq]; exact hp.edge)
  have he : range (fun i => ![(realVertices q i).1,(realVertices q i).2] : Fin n → Plane) =
      (Sharp.hull p).extremePoints ℝ := by rw [eq,hp.extreme]
  obtain ⟨hi,ha⟩ := frame_dictionary _ hr (Sharp.hull p) (by rw [eq]; rfl)
  have count : Nonempty (Fin n ≃ (Sharp.hull p).extremePoints ℝ) := by
    rw [← hp.extreme]
    exact ⟨Equiv.ofInjective _ hp.inj⟩
  have int : ∀ x ∈ range (Sharp.castV ∘ p), ∀ i, ∃ a : ℤ, (a : ℝ) = x i := by
    rintro _ ⟨j,rfl⟩ i
    fin_cases i
    · exact ⟨(p j).1,rfl⟩
    exact ⟨(p j).2,rfl⟩
  exact optimize_dictionary _ q hq hr he hi ha
    (Bound.lattice (finite_range _) int hp.inside hn count).1

end Strengthening

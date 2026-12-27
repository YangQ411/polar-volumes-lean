import RoundTwo.Bound
import RoundTwo.StrictGeometry
import RoundTwo.Strict

noncomputable section
namespace RoundTwo.Strict
open PolarVolumes.Area RoundTwo.Polygon IntermediateField
variable {n : ℕ}

theorem improved {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hn : 3 ≤ n) (hp : HasParallel (convexHull ℝ s) n)
    {z : Plane} (hz : z ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) :
    Bound.DegreeAtMost (budget n - 1) (Minimum.area (convexHull ℝ s) z) := by
  obtain ⟨P,x,st,h⟩ := transport hs hq hn hp hz hm
  obtain ⟨e,G,H,r,_⟩ := Loss.R8c_LOSS P
  let k := max (max (2*(P.m-e)) (2*n-2)) (n*(budget n-1+2))
  obtain ⟨c,hc,y,w,rel⟩ := relation P r h (k := k)
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  exact Bound.arithmetic c hc (Bound.scalar_relation st r c rel)

theorem strict {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hn : 3 ≤ n) (hp : HasParallel (convexHull ℝ s) n)
    {z : Plane} (hz : z ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) :
    Module.finrank ℚ ℚ⟮Minimum.area (convexHull ℝ s) z⟯ < budget n := by
  have h := (improved hs hq hn hp hz hm).2.2.2.2
  unfold budget at h ⊢
  omega

theorem equality_excludes_parallel {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hn : 3 ≤ n) {z : Plane} (hz : z ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z)
    (eq : Module.finrank ℚ ℚ⟮Minimum.area (convexHull ℝ s) z⟯ = budget n) :
    ¬ HasParallel (convexHull ℝ s) n :=
  fun hp => (strict hs hq hn hp hz hm).ne eq

end RoundTwo.Strict

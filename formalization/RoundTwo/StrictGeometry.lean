import RoundTwo.BoundGeometry

noncomputable section
namespace RoundTwo.Strict
open PolarVolumes.Area PolarVolumes.Incidence RoundTwo.Polygon Set
variable {n : ℕ}

/-- Two distinct directed edges in a positive cyclic ordering of all extreme vertices. -/
def HasParallel (K : Set Plane) (n : ℕ) : Prop :=
  ∃ v : Fin n → Plane, Function.Injective v ∧ range v = K.extremePoints ℝ ∧
    (∀ i, Edge v i (finRotate n i)) ∧ ∃ i j, i ≠ j ∧
      wedge (v (finRotate n i) - v i) (v (finRotate n j) - v j) = 0

theorem transport {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hn : 3 ≤ n) (hp : HasParallel (convexHull ℝ s) n)
    {z : Plane} (hz : z ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) :
    ∃ (P : CData n) (x : ℝ × ℝ), Bound.Stationary P x (Minimum.area (convexHull ℝ s) z) ∧
      ∃ i j, i ≠ j ∧ P.Parallel i j := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨v,hi,hr,h,i,j,hij,hp⟩ := hp
  let T := fan hi (finRotate n) h (by simpa)
  have hb : T.body = convexHull ℝ s := by
    have hc := closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    rw [← hr,((finite_range v).isClosed_convexHull ℝ).closure_eq] at hc
    exact hc
  have hv (l) : RationalPoint (v l) :=
    hq _ (extremePoints_convexHull_subset (hr ▸ mem_range_self l : v l ∈ (convexHull ℝ s).extremePoints ℝ))
  rw [← hb] at hz hm ⊢
  obtain ⟨b,ho,hq'⟩ := Minimum.rational_interior (show (interior T.body).Nonempty from ⟨z,hz⟩)
  obtain ⟨P,ea,st⟩ := Bound.transport hi h hn b z ho hv hq' hz hm
  refine ⟨P,xy (z-b),st,i,j,hij,?_⟩
  have he : Cyclic.det (facets T b i) (facets T b j) = 0 := by
    have eq : Cyclic.det (facets T b i) (facets T b j) =
        (T.slack i b)⁻¹ * (T.slack j b)⁻¹ *
        wedge (v (finRotate n i) - v i) (v (finRotate n j) - v j) := by
      simp only [Cyclic.det, facets, xy, Fan.normal, Pi.smul_apply, smul_eq_mul]
      change ((T.slack i b)⁻¹ * outward (v i) (v (finRotate n i)) 0) *
        ((T.slack j b)⁻¹ * outward (v j) (v (finRotate n j)) 1) -
        ((T.slack i b)⁻¹ * outward (v i) (v (finRotate n i)) 1) *
        ((T.slack j b)⁻¹ * outward (v j) (v (finRotate n j)) 0) = _
      simp [outward,wedge]
      ring
    rw [eq,hp,mul_zero]
  change Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T b at ea
  rw [← ea] at he
  unfold CData.Parallel
  apply (algebraMap ℚ ℝ).injective
  simpa only [Cyclic.det,map_sub,map_mul,map_zero,Cyclic.specialize] using he

end RoundTwo.Strict

import RoundTwo.CData
import RoundTwo.CyclicSpecialization
import RoundTwo.Geometry

/-! The input consists solely of a polygon, an ordering of its extreme
vertices and a rational interior origin. No critical point is selected. -/

noncomputable section
namespace RoundFour
open RoundTwo RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence

/-- Positively ordered vertices of the given polygon. -/
structure VertexCycle (n : ℕ) (K : Set Plane) where
  hn : 3 ≤ n
  v : Fin n → Plane
  inj : Function.Injective v
  edge : ∀ i, Edge v i (finRotate n i)
  rational : ∀ i, RationalPoint (v i)
  hull : convexHull ℝ (Set.range v) = K
  extremes : Set.range v = K.extremePoints ℝ

variable {n : ℕ} {K : Set Plane}

theorem cycle_exists {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hn : 3 ≤ n) (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    Nonempty (VertexCycle n (convexHull ℝ s)) := by
  obtain ⟨v, hi, h, hr, hb, he⟩ := realize hs hq hn count
  exact ⟨⟨hn, v, hi, h, hr, hb, he⟩⟩

namespace VertexCycle
variable (T : VertexCycle n K)

def polygon : Fan (Fin n) := fan T.inj (finRotate n) T.edge (by simpa using T.hn)

theorem body : T.polygon.body = K := T.hull

/-- Rational coefficients of the normalized outward facet inequalities.
The two determinant conditions in CData follow from the supporting edges. -/
theorem normalize (b : Plane) (hb : b ∈ interior K) (hq : RationalPoint b) :
    ∃ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b := by
  let : NeZero n := ⟨by have := T.hn; omega⟩
  rw [← T.body] at hb
  obtain ⟨a, ha⟩ := (Geometry.normalize T.polygon T.rational b hb hq).1
  have ea : Cyclic.specialize a (algebraMap ℚ ℝ) = facets T.polygon b := by
    funext i
    exact Prod.ext (by simpa [Cyclic.specialize] using (ha i).1)
      (by simpa [Cyclic.specialize] using (ha i).2)
  refine ⟨⟨a, T.hn, ?_, ?_⟩, ea⟩
  · intro i
    have H := Lines.adjacent T.inj T.edge (by simpa using T.hn) b hb i
    change 0 < Cyclic.det (facets T.polygon b i) (facets T.polygon b (finRotate n i)) at H
    rw [← ea] at H
    simp only [Cyclic.det, Cyclic.specialize,
      show ∀ t : ℚ, algebraMap ℚ ℝ t = (t : ℝ) from fun _ => rfl] at H
    unfold Cyclic.det
    apply (Rat.cast_pos (K := ℝ)).mp
    push_cast
    exact H
  · intro i j k ij ki kj
    have H := Lines.general T.inj T.edge (by simpa using T.hn) b hb ij ki kj
    change Cyclic.tri (facets T.polygon b i) (facets T.polygon b j)
      (facets T.polygon b k) ≠ 0 at H
    rw [← ea] at H
    simp only [Cyclic.tri, Cyclic.det, Cyclic.specialize,
      show ∀ t : ℚ, algebraMap ℚ ℝ t = (t : ℝ) from fun _ => rfl] at H
    unfold Cyclic.tri Cyclic.det
    intro he
    apply H
    have h' := congrArg (fun q : ℚ => (q : ℝ)) he
    push_cast at h'
    exact h'

end VertexCycle

/-- Evaluate a rational affine polynomial in translated coordinates. -/
def evalAt (x : ℝ × ℝ) : MvPolynomial (Fin 2) ℚ →+* ℝ :=
  (Clearing.atPair x).comp (MvPolynomial.map (algebraMap ℚ ℝ))

/-- Ordinary polar area on the whole interior, in the same affine chart
whose polynomial derivatives define the critical ideal. -/
theorem VertexCycle.area (T : VertexCycle n K) (b : Plane) (hb : b ∈ interior K)
    (P : CData n) (ea : Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b)
    (z : Plane) (hz : z ∈ interior K) :
    evalAt (xy (z-b)) (Cyclic.D P.a) ≠ 0 ∧
    Minimum.area K z = evalAt (xy (z-b)) (Cyclic.N P.σ P.a P.apex) /
      evalAt (xy (z-b)) (Cyclic.D P.a) := by
  let : NeZero n := ⟨by have := T.hn; omega⟩
  have hb' : b ∈ interior T.polygon.body := by rwa [T.body]
  have hz' : z ∈ interior T.polygon.body := by rwa [T.body]
  obtain ⟨hp, he, _⟩ := Geometry.area T.polygon b hb' z hz'
  have ec : cyclic T.polygon = P.σ := Equiv.ext (fun _ => rfl)
  rw [T.body, ec] at he
  have hd := (Clearing.unit_D (facets T.polygon b) (xy (z-b))).mpr
    (fun i => isUnit_iff_ne_zero.mpr (hp i).ne')
  rw [Clearing.signed_quotient P.σ _ P.apex _ P.ne hd, Ring.inverse_eq_inv] at he
  simp only [evalAt, RingHom.comp_apply, Cyclic.map_D, Cyclic.map_N, ea]
  exact ⟨hd.ne_zero, by rw [he, div_eq_mul_inv, mul_comm]⟩

end RoundFour

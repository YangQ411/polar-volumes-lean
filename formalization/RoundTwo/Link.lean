import RoundTwo.Cut
import RoundTwo.FAngular

/-! # The sphere-normalized Riemannian volume of every compatible link -/
noncomputable section
open MeasureTheory Set IntermediateField PolarVolumes.Area
open scoped ENNReal
namespace RoundTwo.Link
open FC FA FG Polygon

variable {L : Type} [MeasurableSpace L] {P : Set Plane} {x : Plane}
  {ν : Measure L} {μ : Measure (ℝ × L)} {n : ℕ} {s : Set Plane}

/-- The part of the coordinate data needed for volume. Einstein curvature,
smooth compactness and the good-cone conditions can be forgotten after
passing to these local descriptions. There is just one cone metric measure. -/
structure Geometry (P : Set Plane) (x : Plane) (ν : Measure L) (μ : Measure (ℝ × L)) where
  toric : Orbits L P x
  regular : Angular μ toric
  lower : Strata μ (exceptional toric)
  product : Radial ν μ

def ratio (ν : Measure L) := (ν univ).toReal / Real.pi^3

def Identities (P : Set Plane) (x : Plane) (ν : Measure L) (μ : Measure (ℝ × L)) : Prop :=
  μ (region L) < ∞ ∧ ν univ < ∞ ∧
  μ (region L) = volume (cut P x 3 (1/2)) * ENNReal.ofReal period ^ 3 ∧
  μ (region L) = ENNReal.ofReal (1/6) * ν univ ∧
  (ν univ).toReal = 6 * (2 * Real.pi)^3 * (volume (cut P x 3 (1/2))).toReal ∧
  (ν univ).toReal = 2 * Real.pi^3 * Minimum.area P x / 27 ∧
  ratio ν = 2 * Minimum.area P x / 27

theorem compare (hx : x ∈ interior P) (hp : Cut.Pointwise P x) (a : Geometry P x ν μ) :
    Identities P x ν μ := by
  have ha := FG.angular a.regular a.lower
  have hr := FG.radial a.product
  have hf : μ (region L) < ∞ := by
    rw [ha]
    exact ENNReal.mul_lt_top (finite_cut hx (by norm_num) _) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hl : ν univ < ∞ := by
    rw [hr] at hf
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top (by norm_num)] at hf
    exact lt_irrefl _ hf
  have e := congrArg ENNReal.toReal (hr.symm.trans ha)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, 
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/6 by norm_num), period] at e
  have k : (ν univ).toReal = 6 * (2 * Real.pi)^3 * (volume (cut P x 3 (1/2))).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity)] at e
    linarith
  have d : (ν univ).toReal = 2 * Real.pi^3 * Minimum.area P x / 27 := by
    rw [k,hp.2.2.2.2]
    ring
  refine ⟨hf,hl,ha,hr,k,d,?_⟩
  rw [ratio,d]
  field_simp


def Arithmetic (P : Set Plane) (x : Plane) (n : ℕ) (ν : Measure L) : Prop :=
  ℚ⟮ratio ν⟯ = ℚ⟮Minimum.area P x⟯ ∧
  ℚ⟮ratio ν⟯ = ℚ⟮Cut.normalized P x⟯ ∧
  Module.finrank ℚ ℚ⟮ratio ν⟯ = Module.finrank ℚ ℚ⟮Minimum.area P x⟯ ∧
  Bound.Conclusion n (ratio ν) ∧
  (Strict.HasParallel P n → Module.finrank ℚ ℚ⟮ratio ν⟯ < budget n)

/-- Applies to arbitrary compatible cone and link coordinate data,
including the registered smooth lattice domain. -/
theorem R9b_LINK (hs : s.Finite) (hq : ∀ p ∈ s, RationalPoint p)
    (hn : 3 ≤ n) (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ))
    (hx : x ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) x)
    (a : Geometry (convexHull ℝ s) x ν μ) :
    Cut.Conclusion s n ∧ Identities (convexHull ℝ s) x ν μ ∧
    Arithmetic (convexHull ℝ s) x n ν := by
  have hc := Cut.R9b_CUT hs hq ⟨x,hx⟩ hn count
  refine ⟨hc,?_⟩
  obtain ⟨_,_,_,hp,hmin,_,hb⟩ := hc
  have hi := compare hx (hp x hx) a
  have h := hb x hx ((hmin x hx).mpr hm)
  obtain ⟨_,_,he,_,hr,_,_,ha⟩ := (Transfer.R9b_SCALE hs hq ⟨x,hx⟩ hn count).2 x hx hm
  have eq : ratio ν = 2 * Minimum.area (convexHull ℝ s) x / 27 := hi.2.2.2.2.2.2
  refine ⟨hi,?_⟩
  unfold Arithmetic
  rw [eq]
  refine ⟨by rw [← he,← h.2.1]; exact h.2.2.1,?_,by rw [← hr,← h.2.1]; exact h.2.2.2.1,ha,?_⟩
  · rw [h.2.1,he]
  · intro hpar
    rw [← hr,← h.2.1]
    exact h.2.2.2.2.2 hpar

end RoundTwo.Link

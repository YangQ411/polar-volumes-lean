import RoundTwo.FCVolume
import RoundTwo.FLattice
import RoundTwo.Transfer
import RoundTwo.StrictBound

/-! # The height-one dual cone and the normalized minimum of its unit cut -/
noncomputable section
namespace RoundTwo.Cut
open Set MeasureTheory IntermediateField PolarVolumes.Area RoundTwo.Polygon RoundTwo.FC
open scoped ENNReal

def normalized (P : Set Plane) (x : Plane) : ℝ :=
  6 * (volume (cut P x 1 1)).toReal

def Pointwise (P : Set Plane) (x : Plane) : Prop :=
  (∀ y ∈ cone P, y ≠ 0 → 0 < height x y) ∧
  (∀ c h : ℝ, 0 < c → 0 < h →
    IsCompact (cut P x c h) ∧ MeasurableSet (cut P x c h) ∧
    volume (cut P x c h) < ∞ ∧ volume (frontier (cut P x c h)) = 0 ∧
    (volume (cut P x c h)).toReal = h^3 * Minimum.area P x / (3*c^3)) ∧
  normalized P x = 2 * Minimum.area P x ∧
  (volume (cut P x 3 1)).toReal = Minimum.area P x / 81 ∧
  (volume (cut P x 3 (1/2))).toReal = Minimum.area P x / 648

def AtMinimum (P : Set Plane) (n : ℕ) (z : Plane) : Prop :=
  0 < Minimum.area P z ∧
  normalized P z = 2 * Minimum.area P z ∧
  ℚ⟮normalized P z⟯ = ℚ⟮Minimum.area P z⟯ ∧
  Module.finrank ℚ ℚ⟮normalized P z⟯ = Module.finrank ℚ ℚ⟮Minimum.area P z⟯ ∧
  Bound.Conclusion n (normalized P z) ∧
  (Strict.HasParallel P n → Module.finrank ℚ ℚ⟮normalized P z⟯ < budget n)

def Coordinates (s : Set Plane) : Prop :=
  MeasurableSet FL.cell ∧ volume FL.cell = 1 ∧
  (∀ y : Moment, ∃! m : FL.Lattice, y - FL.embed m ∈ FL.cell) ∧
  (∀ y : Moment, (∀ m : FL.Lattice, ∃ a : ℤ, (a : ℝ) = FL.pair (FL.embed m) y) ↔
    y ∈ range FL.embed) ∧
  (∀ x : Plane, FL.lift x ∈ FL.primal s ↔ x ∈ convexHull ℝ s) ∧
  {y | ∀ v ∈ FL.primal s, 0 ≤ FL.pair v y} = cone (convexHull ℝ s) ∧
  (∀ c x y, FL.pair (c • FL.lift x) y = c * height x y) ∧
  ((∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i) →
    ∀ x ∈ (convexHull ℝ s).extremePoints ℝ, ∃ m : FL.Lattice, m.2 = 1 ∧ FL.embed m = FL.lift x)

theorem coordinates (s : Set Plane) : Coordinates s :=
  ⟨FL.cell_measurable, FL.covolume, FL.fundamental, FL.dual_lattice, FL.section_one s,
    FL.dual_cone s, FL.pair_direction, fun hl _ hx => FL.integral_lifts hl hx⟩

def Conclusion (s : Set Plane) (n : ℕ) : Prop :=
  let P := convexHull ℝ s
  cone P = cone s ∧ cone P = cone (P.extremePoints ℝ) ∧ Coordinates s ∧
  (∀ x ∈ interior P, Pointwise P x) ∧
  (∀ z ∈ interior P, IsMinOn (normalized P) (interior P) z ↔
    IsMinOn (Minimum.area P) (interior P) z) ∧
  (∃! z, z ∈ interior P ∧ IsMinOn (normalized P) (interior P) z) ∧
  (∀ z ∈ interior P, IsMinOn (normalized P) (interior P) z → AtMinimum P n z)

variable {n : ℕ} {s : Set Plane}

theorem pointwise (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ))
    {x : Plane} (hx : x ∈ interior (convexHull ℝ s)) : Pointwise (convexHull ℝ s) x := by
  have eq (c h : ℝ) (hc : 0 < c) (hh : 0 < h) := FC.scaled hs hq hn count hx hc hh
  refine ⟨fun _ hy => positive hx hy, fun c h hc hh =>
    ⟨compact_cut hx hc h,(closed_cut _ _ _ _).measurableSet,finite_cut hx hc h,
      cut_frontier _ _ _ _,eq c h hc hh⟩,?_,?_,?_⟩
  · rw [normalized,eq 1 1 (by norm_num) (by norm_num)]
    ring
  · rw [eq 3 1 (by norm_num) (by norm_num)]
    ring
  · rw [eq 3 (1/2) (by norm_num) (by norm_num)]
    ring

theorem min_iff {P : Set Plane} (hp : ∀ x ∈ interior P, Pointwise P x)
    {z : Plane} (hz : z ∈ interior P) :
    IsMinOn (normalized P) (interior P) z ↔ IsMinOn (Minimum.area P) (interior P) z := by
  constructor
  · intro hm y hy
    have he : normalized P z ≤ normalized P y := hm hy
    rw [(hp z hz).2.2.1,(hp y hy).2.2.1] at he
    exact le_of_mul_le_mul_left he (by norm_num)
  · intro hm y hy
    change normalized P z ≤ normalized P y
    rw [(hp z hz).2.2.1,(hp y hy).2.2.1]
    exact mul_le_mul_of_nonneg_left (hm hy) (by norm_num)

/-- The proof works for rational generators, in particular for every original
lattice polygon. The measure is ambient product volume throughout. -/
theorem R9b_CUT (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    Conclusion s n := by
  obtain ⟨⟨z,⟨hz,hm⟩,hu⟩,ha⟩ := Transfer.R9b_SCALE hs hq hd hn count
  have hp : ∀ x ∈ interior (convexHull ℝ s), Pointwise (convexHull ℝ s) x :=
    fun _ hx => pointwise hs hq hn count hx
  refine ⟨cone_hull s,cone_extreme hs,coordinates s,hp,fun _ hx => min_iff hp hx,
    ⟨z,⟨hz,(min_iff hp hz).mpr hm⟩,fun y hy => hu y ⟨hy.1,(min_iff hp hy.1).mp hy.2⟩⟩,?_⟩
  intro y hy hmin
  have h := (min_iff hp hy).mp hmin
  obtain ⟨hpos,he,_,hr,_,_,hb,_⟩ := ha y hy h
  have eq := (hp y hy).2.2.1
  refine ⟨hpos,eq,?_,?_,?_,?_⟩
  · rw [eq,← he]
  · rw [eq,← hr]
  · rwa [eq]
  · intro hpar
    rw [eq,← hr]
    exact Strict.strict hs hq hn hpar hy h

theorem lattice (hs : s.Finite) (hl : ∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    Conclusion s n := by
  refine R9b_CUT hs ?_ hd hn count
  intro x hx i
  obtain ⟨a,ha⟩ := hl x hx i
  exact ⟨(a : ℚ),by simpa using ha⟩

end RoundTwo.Cut

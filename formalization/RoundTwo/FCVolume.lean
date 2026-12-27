import RoundTwo.FCSection
import RoundTwo.Minimum
import Results.TruncatedVolume
import Mathlib.Analysis.Convex.Measure

/-! # Lattice cuts via the original height-last coordinate order -/
noncomputable section
open Set MeasureTheory PolarVolumes.Area PolarVolumes.Truncation
open scoped ENNReal
namespace RoundTwo.FC

/-- Swapping the storage order of the two factors preserves product Haar measure. -/
theorem swap_measure :
    MeasurePreserving (Prod.swap : Moment → ℝ × Plane) volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

theorem convex_cone (P : Set Plane) : Convex ℝ (cone P) := by
  intro y hy z hz a b ha hb _ p hp
  have h := add_nonneg (mul_nonneg ha (hy _ hp)) (mul_nonneg hb (hz _ hp))
  simp only [height, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linarith

theorem cone_frontier (P : Set Plane) : volume (frontier (cone P)) = 0 := by
  rw [Measure.volume_eq_prod]
  exact (convex_cone P).addHaar_frontier _

theorem convex_cut (P : Set Plane) (x : Plane) (c h : ℝ) : Convex ℝ (cut P x c h) := by
  intro y hy z hz a b ha hb hab
  refine ⟨convex_cone P hy.1 hz.1 ha hb hab,?_⟩
  have h₀ := add_le_add (mul_le_mul_of_nonneg_left hy.2 ha) (mul_le_mul_of_nonneg_left hz.2 hb)
  rw [← add_mul, hab, one_mul] at h₀
  simp only [height, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₀ ⊢
  linarith

theorem cut_frontier (P : Set Plane) (x : Plane) (c h : ℝ) :
    volume (frontier (cut P x c h)) = 0 := by
  rw [Measure.volume_eq_prod]
  exact (convex_cut P x c h).addHaar_frontier _

open scoped Pointwise in
theorem section_area_real (P : Set Plane) (x : Plane) (t : ℝ) :
    (volume (t • polar P x)).toReal = t^2 * Minimum.area P x := by
  rw [section_area,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

variable {ι : Type} (F : Fan ι)

theorem polar_eq (x : Plane) : FC.polar F.body x = F.translatedPolar x := rfl

theorem trunc_swap (x : Plane) {c : ℝ} (hc : 0 < c) (h : ℝ) :
    cut F.body x c h = Prod.swap ⁻¹' trunc F x (h/c) := by
  unfold cut Fan.body
  rw [cone_hull]
  ext y
  simp only [mem_ofPred_eq, cone, mem_preimage,
    Set.forall_mem_range, height, trunc, Prod.fst_swap, Prod.snd_swap, le_div_iff₀ hc]
  constructor
  · rintro ⟨hy,hx⟩
    exact ⟨by rwa [add_comm,mul_comm],fun i => by rw [add_comm]; exact hy i⟩
  · rintro ⟨hx,hy⟩
    exact ⟨fun i => by rw [add_comm]; exact hy i,by rwa [add_comm,mul_comm]⟩

theorem swap_volume (x : Plane) {c : ℝ} (hc : 0 < c) (h : ℝ) :
    volume (cut F.body x c h) = volume (trunc F x (h/c)) := by
  rw [trunc_swap F x hc h]
  exact swap_measure.measure_preimage (trunc_closed F x (h/c)).measurableSet.nullMeasurableSet

theorem finite_cut {P : Set Plane} {x : Plane} (hx : x ∈ interior P) {c : ℝ} (hc : 0 < c)
    (h : ℝ) : volume (cut P x c h) < ∞ :=
  (compact_cut hx hc h).measure_lt_top

theorem scaled_fan {x : Plane} (hx : x ∈ interior F.body) {c h : ℝ}
    (hc : 0 < c) (hh : 0 < h) :
    (volume (cut F.body x c h)).toReal = h^3 * Minimum.area F.body x / (3*c^3) := by
  rw [swap_volume F x hc, cone_real F x hx _ (by positivity)]
  change (h / c)^3 / 3 * F.polarArea x = h^3 * F.polarArea x / (3*c^3)
  rw [div_pow]
  field_simp

theorem scaled {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, Polygon.RationalPoint x)
    {n : ℕ} (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ))
    {x : Plane} (hx : x ∈ interior (convexHull ℝ s)) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    (volume (cut (convexHull ℝ s) x c h)).toReal =
      h^3 * Minimum.area (convexHull ℝ s) x / (3*c^3) := by
  obtain ⟨v,hi,he,_,hb,_⟩ := Polygon.realize hs hq hn count
  rw [← hb] at hx ⊢
  exact scaled_fan _ hx hc hh

end RoundTwo.FC

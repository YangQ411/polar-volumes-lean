import RoundTwo.FCBase
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Compact cuts and the unit-Jacobian section map -/
noncomputable section
open Set MeasureTheory PolarVolumes.Area
open scoped Pointwise ENNReal
namespace RoundTwo.FC

variable {P : Set Plane} {x : Plane}

theorem compact_cut (hx : x ∈ interior P) {c : ℝ} (hc : 0 < c) (h : ℝ) :
    IsCompact (cut P x c h) := by
  let S := Metric.sphere (0 : Moment) 1 ∩ cone P
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right (closed_cone P)
  have hunit : ∀ y ∈ S, ‖y‖ = 1 := fun _ hy => by simpa [Metric.mem_sphere] using hy.1
  have hn : S.Nonempty := by
    refine ⟨(0,1),?_,?_⟩
    · simp [Prod.norm_def]
    · intro p _
      simp [height, dot]
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hn (height_cont x).continuousOn
  have hz0 := positive hx hz.2 (show z ≠ 0 by
    intro h0
    simpa [h0] using hunit _ hz)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed_cut P x c h,?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 (h / (c * height x z)),?_⟩
  intro y hy
  by_cases h0 : y = 0
  · simp only [h0,norm_zero]
    exact le_max_left _ _
  apply le_max_of_le_right
  have hn0 : 0 < ‖y‖ := norm_pos_iff.mpr h0
  have hsy : ‖y‖⁻¹ • y ∈ S := by
    refine ⟨?_, cone_smul hy.1 (by positivity)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_cancel₀ hn0.ne']
  have ht : height x z ≤ ‖y‖⁻¹ * height x y := by
    simpa only [height,Prod.smul_fst,Prod.smul_snd,dot_smul,smul_eq_mul,mul_add] using
      (show height x z ≤ height x (‖y‖⁻¹ • y) from hmin hsy)
  rw [le_inv_mul_iff₀ hn0] at ht
  rw [le_div_iff₀ (mul_pos hc hz0), mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans hy.2

def polar (P : Set Plane) (x : Plane) : Set Plane :=
  {w | ∀ p ∈ P, dot (p - x) w ≤ 1}

def shear (x : Plane) : Moment →ₗ[ℝ] Moment where
  toFun y := (-y.1,height x y)
  map_add' y z := by
    apply Prod.ext
    · simp [add_comm]
    · simp [height, dot]
      ring
  map_smul' a y := by
    apply Prod.ext
    · simp
    · simp [height,dot]
      ring

theorem involutive (x : Plane) : Function.Involutive (shear x) := by
  intro y
  change (- -y.1, dot x (-y.1) + (dot x y.1 + y.2)) = y
  rw [neg_neg]
  refine Prod.ext rfl ?_
  simp [dot]
  ring

theorem shear_det (x : Plane) : |LinearMap.det (shear x)| = 1 := by
  have he : (shear x).comp (shear x) = LinearMap.id :=
    LinearMap.ext (involutive x)
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  nlinarith [sq_abs (LinearMap.det (shear x)), abs_nonneg (LinearMap.det (shear x))]

def measurableShear (x : Plane) : Moment ≃ᵐ Moment where
  toFun := shear x
  invFun := shear x
  left_inv := involutive x
  right_inv := involutive x
  measurable_toFun := (shear x).continuous_of_finiteDimensional.measurable
  measurable_invFun := (shear x).continuous_of_finiteDimensional.measurable

theorem shear_volume (x : Plane) (S : Set Moment) : volume (shear x '' S) = volume S := by
  rw [Measure.volume_eq_prod,Measure.addHaar_image_linearMap, shear_det, ENNReal.ofReal_one, one_mul]

theorem transformed (x : Plane) (y : Moment) :
    shear x y ∈ cone P ↔ ∀ p ∈ P, dot (p-x) y.1 ≤ y.2 := by
  simp only [cone,mem_ofPred_eq]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  change 0 ≤ dot p (-y.1) + (dot x y.1 + y.2) ↔ _
  simp only [dot, Pi.sub_apply, Pi.neg_apply]
  constructor <;> intro h <;> linarith

theorem section_zero (hx : x ∈ interior P) :
    {w : Plane | ∀ p ∈ P, dot (p-x) w ≤ 0} = {0} := by
  ext w
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hw => ?_,by rintro rfl; simp [dot]⟩
  have hy := (transformed (P := P) x (w,0)).mpr hw
  by_contra h
  have he : shear x (w,0) ≠ 0 := by
    intro hz
    exact h (congrArg Prod.fst ((involutive x).injective (hz.trans (map_zero _).symm)))
  have hp := positive hx hy he
  change 0 < (shear x (shear x (w,0))).2 at hp
  rw [involutive x (w,0)] at hp
  exact lt_irrefl _ hp

theorem section_positive (P : Set Plane) (x : Plane) {t : ℝ} (ht : 0 < t) :
    {w : Plane | ∀ p ∈ P, dot (p-x) w ≤ t} = t • polar P x := by
  ext w
  constructor
  · intro hw
    refine ⟨t⁻¹ • w, fun p hp => ?_, smul_inv_smul₀ ht.ne' w⟩
    rw [dot_smul, inv_mul_le_iff₀ ht, mul_one]
    exact hw p hp
  · rintro ⟨u,hu,rfl⟩ p hp
    rw [dot_smul]
    exact mul_le_of_le_one_right ht.le (hu p hp)

theorem section_area (P : Set Plane) (x : Plane) (t : ℝ) :
    volume (t • polar P x) = ENNReal.ofReal (t^2) * volume (polar P x) := by
  rw [Measure.addHaar_smul]
  simp only [Plane,Module.finrank_pi,Fintype.card_fin,abs_of_nonneg (sq_nonneg t)]

theorem region (hx : x ∈ interior P) {c : ℝ} (hc : 0 < c) (h : ℝ) :
    shear x '' cut P x c h =
    {y : Moment | 0 ≤ y.2 ∧ y.2 ≤ h/c ∧ y.1 ∈ y.2 • polar P x} := by
  ext y
  have he : y ∈ shear x '' cut P x c h ↔ shear x y ∈ cut P x c h :=
    ⟨by rintro ⟨u,hu,rfl⟩; rwa [involutive x u], fun hy => ⟨_,hy,involutive x y⟩⟩
  have ht : height x (shear x y) = y.2 := congrArg Prod.snd (involutive x y)
  rw [he]
  simp only [cut,mem_ofPred_eq,ht,le_div_iff₀ hc]
  constructor
  · rintro ⟨hy,hc'⟩
    have hpos : 0 ≤ y.2 := ht ▸ hy x (interior_subset hx)
    refine ⟨hpos,by rwa [mul_comm],?_⟩
    have hs := (transformed x y).mp hy
    rcases hpos.eq_or_lt with h0 | h0
    · have hw : y.1 ∈ ({0} : Set Plane) :=
        (section_zero hx) ▸ (show y.1 ∈ {w : Plane | ∀ p ∈ P, dot (p-x) w ≤ 0}
          from fun p hp => (hs p hp).trans h0.ge)
      refine ⟨0,by simp [polar,dot],?_⟩
      simp only [smul_zero,mem_singleton_iff.mp hw]
    · rw [← section_positive P x h0]
      exact hs
  · rintro ⟨ht0,ht1,w,hw,hw'⟩
    refine ⟨(transformed x y).mpr (fun p hp => ?_),by rwa [mul_comm]⟩
    rw [← hw',dot_smul]
    exact mul_le_of_le_one_right ht0 (hw p hp)

end RoundTwo.FC

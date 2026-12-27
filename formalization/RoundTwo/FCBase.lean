import Results.PolarArea
import Mathlib.Analysis.Convex.KreinMilman

/-! # Height-last moment coordinates for an arbitrary polygon -/
noncomputable section
open Set PolarVolumes.Area
namespace RoundTwo.FC

abbrev Moment := Plane × ℝ

def height (x : Plane) (y : Moment) : ℝ := dot x y.1 + y.2

def cone (P : Set Plane) : Set Moment := {y | ∀ p ∈ P, 0 ≤ height p y}

def cut (P : Set Plane) (x : Plane) (c h : ℝ) : Set Moment :=
  {y | y ∈ cone P ∧ c * height x y ≤ h}

theorem cone_hull (s : Set Plane) : cone (convexHull ℝ s) = cone s := by
  ext y
  constructor
  · exact fun hy p hp => hy p (subset_convexHull ℝ s hp)
  intro hy p hp
  have cv : Convex ℝ {v | -y.2 ≤ dot v y.1} := by
    apply convex_halfSpace_ge
    constructor
    · intro x z; simp [dot]; ring
    · intro r x; simp [dot]; ring
  have h : s ⊆ {v | -y.2 ≤ dot v y.1} := by
    intro v hv
    change -y.2 ≤ dot v y.1
    have h0 : 0 ≤ dot v y.1 + y.2 := hy v hv
    linarith
  have h1 : -y.2 ≤ dot p y.1 := convexHull_min h cv hp
  unfold height
  linarith

theorem cone_extreme {s : Set Plane} (hs : s.Finite) :
    cone (convexHull ℝ s) = cone ((convexHull ℝ s).extremePoints ℝ) := by
  have hf : ((convexHull ℝ s).extremePoints ℝ).Finite := hs.subset extremePoints_convexHull_subset
  have h := closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  rw [(hf.isClosed_convexHull ℝ).closure_eq] at h
  exact congrArg cone h.symm |>.trans (cone_hull _)

theorem height_cont (x : Plane) : Continuous (height x) := by
  unfold height dot
  fun_prop

theorem closed_cone (P : Set Plane) : IsClosed (cone P) := by
  simp only [cone, ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le continuous_const (height_cont p)

theorem closed_cut (P : Set Plane) (x : Plane) (c h : ℝ) : IsClosed (cut P x c h) :=
  (closed_cone P).inter (isClosed_le (continuous_const.mul (height_cont x)) continuous_const)

theorem cone_smul {P : Set Plane} {y : Moment} (hy : y ∈ cone P) {a : ℝ} (ha : 0 ≤ a) :
    a • y ∈ cone P := by
  intro p hp
  simpa only [height, Prod.smul_fst, Prod.smul_snd, dot_smul, smul_eq_mul, mul_add]
    using mul_nonneg ha (hy p hp)

theorem positive {P : Set Plane} {x : Plane} (hx : x ∈ interior P)
    {y : Moment} (hy : y ∈ cone P) (hne : y ≠ 0) : 0 < height x y := by
  have op : IsOpen ((fun t : ℝ => x - t • y.1) ⁻¹' interior P) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨ε,hε,hin⟩ := Metric.isOpen_iff.mp op 0 (by simpa)
  have hm : x - (ε/2) • y.1 ∈ P := interior_subset (hin (show ε/2 ∈ Metric.ball (0:ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith))
  have h := hy _ hm
  by_contra! h0
  have u : (y.1 0)^2 + (y.1 1)^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0 < ε/2 by positivity)
    simp only [height, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h h0
    linarith
  have hz : y.1 = 0 := plane_ext (by simp; nlinarith [sq_nonneg (y.1 1)])
    (by simp; nlinarith [sq_nonneg (y.1 0)])
  exact hne (Prod.ext hz (by
    have ht := le_antisymm h0 (hy _ (interior_subset hx))
    simpa [height, dot, hz] using ht))

end RoundTwo.FC

import Results.NormalizeFrame
import Mathlib.MeasureTheory.Function.Jacobian
import Results.NormalizeSmall
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 600000

variable {α δ : ℝ}

def T (x₀ : E) (S : M) (ρ : ℝ) (x : E) := chart x₀ S (ρ • x)

lemma small_affine (x₀ : E) (S : M) {U : Set E} (hu : U ∈ 𝓝 x₀) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), (∀ x : E, ‖x‖ ≤ 1/4 → T x₀ S ρ x ∈ U) ∧
      ∀ x y, dist (T x₀ S ρ x) (T x₀ S ρ y) ≤ dist x y := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hu
  have ht : Tendsto (fun ρ : ℝ => ‖lin S‖ * ρ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! ((continuous_const (y:=‖lin S‖)).mul continuous_id').continuousWithinAt
      (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hr),
    ht.eventually (gt_mem_nhds zero_lt_one)] with ρ (hρ : 0 < ρ)
    (h : ‖lin S‖ * ρ < r) (hk : ‖lin S‖ * ρ < 1)
  constructor
  · intro x hx
    apply hb
    rw [mem_ball,dist_eq_norm,T,chart,add_sub_cancel_left]
    refine ((lin S).le_opNorm _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,← mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (by linarith)) h
  intro x y
  rw [T,T,chart,chart,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,← smul_sub,dist_eq_norm]
  refine ((lin S).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hk.le

lemma forcing {U : Set E} {g : E → ℝ} {N : ℝ} (hα : 0 < α) (hn : 0 ≤ N)
    (hg : Bound U α N g) (d ρ : ℝ) (F : E → E)
    (hu : ∀ x : E, ‖x‖ ≤ 1/4 → F x ∈ U)
    (hF : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    LocalBound (fun x => ρ^2 * (g (F x) + d)) α (ρ^2 * (N + |d|)) := by
  constructor
  · intro x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add_left (hg.1 _ (hu x hx.le)) _)) (sq_nonneg _)
  intro x y hx hy
  rw [Real.norm_eq_abs,← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hg.2 _ (hu x hx.le) _ (hu y hy.le)).trans ?_) (sq_nonneg _)
  exact mul_le_mul (by simpa using abs_nonneg d)
    (Real.rpow_le_rpow dist_nonneg (hF x y) hα.le) (by positivity) (by positivity)

#print axioms forcing
#print axioms small_affine

theorem jac (S : M) (ρ : ℝ) :
    LinearMap.det (ρ • (lin S).toLinearMap) = ρ^4 * S.det := by
  rw [LinearMap.det_smul]
  have h : LinearMap.det (lin S).toLinearMap = S.det := by
    change LinearMap.det (Matrix.toEuclideanLin S) = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
  simp [h,E]

open MeasureTheory
lemma derivative (x₀ x : E) (S : M) (ρ : ℝ) :
    HasFDerivAt (T x₀ S ρ) (ρ • lin S) x := by
  have e : T x₀ S ρ = fun y => x₀ + ρ • lin S y := by
    funext y
    simp [T,chart]
  rw [e]
  exact (((lin S).hasFDerivAt).const_smul ρ).const_add x₀

lemma cancel {S : M} (hs : S.PosDef) (x : E) :
    lin S⁻¹ (lin S x) = x := by
  have h := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hs.det_pos.ne')
  change ((Matrix.toEuclideanCLM (𝕜:=ℝ) S⁻¹ * Matrix.toEuclideanCLM (𝕜:=ℝ) S) : E →L[ℝ] E) x = x
  rw [← map_mul,h,map_one]
  rfl

lemma injective {S : M} (hs : S.PosDef) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (T x₀ S ρ) := by
  intro x y h
  unfold T chart at h
  have k := congrArg (lin S⁻¹) (add_left_cancel h)
  rw [cancel hs,cancel hs] at k
  simpa [inv_smul_smul₀ hρ.ne'] using congrArg (fun v : E => ρ⁻¹ • v) k

theorem integral {S : M} (hs : S.PosDef) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set E} (hD : MeasurableSet D) (G : E → ℝ) :
    (∫ y in T x₀ S ρ '' D, G y) = (ρ^4 * S.det) * ∫ x in D, G (T x₀ S ρ x) := by
  have e := integral_image_eq_integral_abs_det_fderiv_smul
    (f:=T x₀ S ρ) (f':=fun _ => ρ • lin S) volume hD
    (fun x _ => (derivative x₀ x S ρ).hasFDerivWithinAt) (injective hs x₀ hρ).injOn G
  have j : (ρ • lin S).det = ρ^4 * S.det := jac S ρ
  have hd := hs.det_pos
  simpa only [j,abs_of_pos (by positivity : 0 < ρ^4 * S.det),smul_eq_mul,integral_const_mul] using e

theorem square_mass {S : M} (hs : S.PosDef) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set E} (hD : MeasurableSet D) (F : E → ℝ) :
    (∫ x in D, (F (T x₀ S ρ x))^2) =
      (ρ^4 * S.det)⁻¹ * ∫ y in T x₀ S ρ '' D, (F y)^2 := by
  have hd := hs.det_pos
  rw [integral hs x₀ hρ hD (fun y => (F y)^2),inv_mul_cancel_left₀ (by positivity : ρ^4 * S.det ≠ 0)]

#print axioms square_mass
end PolarVolumes.Schauder.Newton.Affine

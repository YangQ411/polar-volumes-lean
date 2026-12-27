import Results.CWeakMap
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

abbrev Tor := Fin 2 → Circle
def whole : PositiveCompacts Tor := ⟨⟨univ,isCompact_univ⟩,by simp⟩
abbrev μ : Measure Tor := Measure.haarMeasure whole
instance : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀:=whole)⟩

def vec (t : Tor) : Z := fun i => t i
def rot (t : Tor) (z : Z) := vec t * z
def avg (θ : Z → ℝ) (z : Z) := ∫ t : Tor, θ (rot t z) ∂μ

theorem vec_cont : Continuous vec := continuous_pi fun i =>
  continuous_subtype_val.comp (continuous_apply i)

theorem rot_cont : Continuous (fun w : Tor × Z => rot w.1 w.2) :=
  (vec_cont.comp continuous_fst).mul continuous_snd

def rotOne (t : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := (t : ℂ) * z
  invFun z := ((t⁻¹ : Circle) : ℂ) * z
  left_inv z := by dsimp only; rw [← mul_assoc,← Circle.coe_mul,inv_mul_cancel]; simp
  right_inv z := by dsimp only; rw [← mul_assoc,← Circle.coe_mul,mul_inv_cancel]; simp
  map_add' := mul_add _
  map_smul' r z := by simp [mul_left_comm]
  norm_map' z := by simp

lemma rot_volume (t : Tor) : MeasurePreserving (rot t) volume volume :=
  volume_preserving_pi (f:=fun i => ⇑(rotOne (t i)))
    (fun i => (rotOne (t i)).measurePreserving)

lemma rot_mul (a b : Tor) (z : Z) : rot a (rot b z) = rot (a*b) z := by
  ext i
  simp [rot,vec,mul_assoc]

lemma rot_left (t : Tor) (z : Z) : rot t⁻¹ (rot t z) = z := by
  rw [rot_mul,inv_mul_cancel]
  ext i
  simp [rot,vec]

lemma avg_rot (θ : Z → ℝ) (z : Z) (t : Tor) : avg θ (rot t z) = avg θ z := by
  unfold avg
  simp_rw [rot_mul,mul_comm _ t]
  exact integral_mul_left_eq_self (fun a : Tor => θ (rot a z)) t

lemma avg_smooth {θ : Z → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (avg θ) := by
  let ν := Measure.map vec μ
  let K := Set.range vec
  have hk : IsCompact K := isCompact_range vec_cont
  have hm : ν.restrict K = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact ae_map_iff vec_cont.measurable.aemeasurable hk.measurableSet |>.mpr
      (Eventually.of_forall fun _ => mem_range_self _)
  have he : avg θ = fun z : Z => ∫ w in K, θ (w*z) ∂ν := by
    funext z
    rw [hm]
    exact (integral_map vec_cont.measurable.aemeasurable
      (hθ.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable).symm
  rw [he]
  exact ContDiff.parametric_integral (μ:=ν) (f:=fun z w : Z => θ (w*z)) hk
    (Set.Subset.refl _) (measure_ne_top _ _) (hθ.comp (contDiff_snd.mul contDiff_fst))

variable {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {s : Set Plane} {θ : Z → ℝ}

lemma rot_proj (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (t : Tor) (z : Z) :
    liftPoint T q₀ (rot t z) = liftPoint T q₀ z := by
  have he : y (rot t z) = y z := by
    funext i
    simp [rot,vec,y,radius]
  simp [liftPoint,he]

theorem avg_test (ht : Test (domain T q₀ s) θ) : Test (domain T q₀ s) (avg θ) := by
  let K := (fun w : Tor × Z => rot w.1 w.2) '' (Set.univ ×ˢ tsupport θ)
  have hk : IsCompact K := (isCompact_univ.prod ht.compact).image rot_cont
  have he : tsupport (avg θ) ⊆ K := by
    refine closure_minimal ?_ hk.isClosed
    intro z hz
    by_contra h
    apply hz
    have ha (t : Tor) : θ (rot t z) = 0 := by
      by_contra hn
      exact h ⟨(t⁻¹,rot t z),⟨trivial,subset_tsupport θ hn⟩,rot_left t z⟩
    simp [avg,ha]
  refine ⟨avg_smooth ht.smooth,hk.of_isClosed_subset (isClosed_tsupport _) he,he.trans ?_⟩
  rintro z ⟨⟨t,w⟩,hw,rfl⟩
  change liftPoint T q₀ (rot t w) ∈ s
  rw [rot_proj]
  exact ht.inside hw.2

#print axioms avg_test
#print axioms avg_rot
end PolarVolumes.LocalLift.Sobolev.Rotation
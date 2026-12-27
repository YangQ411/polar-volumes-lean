import Results.ESpatialAffine
import Results.EImplicitSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

/-- The auxiliary chart translation in the unscaled variables. -/
def translate (t x : E) := x + η x • t

theorem scale_translate (r : ℝ) (h x : E) :
    affineShift r h x = r • translate (r • h) x := by
  change r • x + r^2 • (η x • h) = r • (x + η x • r • h)
  rw [smul_add,pow_two,mul_smul,smul_comm (η x) r]

theorem translate_smooth (t : E) : ContDiff ℝ ∞ (translate t) := by
  have d : ContDiff ℝ ∞ (η : E → ℝ) := η.contDiff
  unfold translate
  fun_prop

theorem translate_compact (t : E) : tsupport (translate t - id) ⊆ closedBall 0 (1/8) := by
  suffices tsupport (translate t - id) ⊆ tsupport η from this.trans η_supp
  apply closure_mono
  intro x hx
  by_contra hn
  have v : η x = 0 := not_ne_iff.mp hn
  apply hx
  simp [translate,v]

theorem translate_diffeomorphism :
    ∀ᶠ t in 𝓝 (0:E), Function.Injective (translate t) ∧
      ∀ x, ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
        (e : E → E) = translate t ∧ ContDiffAt ℝ ∞ e.symm (translate t x) := by
  have d : ContDiff ℝ ∞ (η : E → ℝ) := η.contDiff
  obtain ⟨C,hC,⟨_,hc⟩,hd⟩ := compact_bound d η.hasCompactSupport
  have hi : (ContinuousLinearMap.id ℝ E).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have ht : Tendsto (fun t : E => C*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x:=(0:E))).norm.tendsto.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds he),ht.eventually (gt_mem_nhds zero_lt_one)]
    with t h h'
  change C * ‖t‖ < 1 at h'
  change C * ‖t‖ < ε at h
  constructor
  · intro x y hxy
    by_contra hn
    have hm : x-y = (η y - η x) • t := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      rw [add_comm _ y]
      exact hxy
    have hyp := hc y x
    rw [Real.rpow_one,dist_comm] at hyp
    have hlt := mul_lt_mul_of_pos_right h' (dist_pos.mpr hn)
    rw [one_mul,dist_eq_norm x y] at hlt
    have hle : ‖x-y‖ ≤ C * dist x y * ‖t‖ := by
      rw [hm,norm_smul]
      exact mul_le_mul_of_nonneg_right hyp (norm_nonneg _)
    rw [dist_eq_norm] at hle
    rw [mul_right_comm] at hle
    exact (not_lt_of_ge hle) hlt
  intro x
  let F := ContinuousLinearMap.id ℝ E + (fderiv ℝ η x).smulRight t
  have hi' : F.IsInvertible := by
    apply hε
    rw [mem_ball,dist_eq_norm]
    unfold F
    rw [add_sub_cancel_left,ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg t)).trans_lt h
  obtain ⟨A,hA⟩ := hi'
  have ha : HasFDerivAt (translate t) (A : E →L[ℝ] E) x := by
    rw [hA]
    exact (hasFDerivAt_id (𝕜:=ℝ) x).add ((d.differentiable (by simp) x).hasFDerivAt.smul_const t)
  have hs := (translate_smooth t).contDiffAt (x:=x)
  have hz : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hs.toOpenPartialHomeomorph _ ha hz, hs.mem_toOpenPartialHomeomorph_source ha hz,
    rfl,hs.to_localInverse ha hz⟩
#print axioms translate_diffeomorphism
end PolarVolumes.Spatial


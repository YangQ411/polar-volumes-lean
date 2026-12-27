import Results.PerturbLocal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2800000

variable {α δ : ℝ}

def shrink (ρ : ℝ) (x : E) : ℝ × E := (ρ,ρ • x)

lemma shrink_norm {ρ : ℝ} (hρ : 0 < ρ) {x : E} (hx : ‖x‖ < 1/4) : ‖shrink ρ x‖ = ρ := by
  change max ‖ρ‖ ‖ρ • x‖ = ρ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
  exact max_eq_left (by nlinarith)

lemma shrink_dist {ρ : ℝ} (hρ : 0 < ρ) (x y : E) :
    dist (shrink ρ x) (shrink ρ y) = ρ * dist x y := by
  rw [dist_eq_norm]
  change max ‖ρ - ρ‖ ‖ρ • x - ρ • y‖ = _
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hρ,dist_eq_norm]

lemma local_small {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ × E → V} (ha : ContDiffAt ℝ 1 A 0) (hz : A 0 = 0)
    (hα : 0 < α) (hl : α < 1) (hd : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), LocalBound (fun x => A (shrink ρ x)) α δ := by
  obtain ⟨K,U,hU,hK⟩ := ha.exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (fun ρ : ℝ => (K:ℝ)*ρ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! ((continuous_const (y:=(K:ℝ))).mul continuous_id').continuousWithinAt
      (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    ht.eventually (gt_mem_nhds hd)] with ρ (hρ : 0 < ρ) (h : ρ < r) (hk : (K:ℝ)*ρ < δ)
  have hu {x : E} (hx : ‖x‖ < 1/4) : shrink ρ x ∈ U := by
    apply hb
    rwa [mem_ball,dist_zero_right,shrink_norm hρ hx]
  constructor
  · intro x hx
    have k := hK.dist_le_mul _ (hu hx) 0 (mem_of_mem_nhds hU)
    rw [hz,dist_zero_right,dist_zero_right,shrink_norm hρ hx] at k
    exact k.trans hk.le
  intro x y hx hy
  have k := hK.dist_le_mul _ (hu hx) _ (hu hy)
  rw [shrink_dist hρ,← mul_assoc,dist_eq_norm (A _) (A _)] at k
  have hd1 : dist x y ≤ 1 := by linarith [dist_le_norm_add_norm x y]
  have hh : dist x y ≤ dist x y ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd1 hα.le hl.le
  exact k.trans (mul_le_mul hk.le hh dist_nonneg hd.le)

#print axioms local_small
end PolarVolumes.Schauder.Newton.Affine

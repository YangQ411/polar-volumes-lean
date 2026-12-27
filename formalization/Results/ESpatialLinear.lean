import Results.ESpatialTransport
import Results.OpenPullback
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton


theorem entries_sub_scale {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (t : ℝ) (x : E) :
    entries (fun y => t * (f y - g y)) x = t • (entries f x - entries g x) := by
  have eq : fderiv ℝ (fun y => t * (f y - g y)) = fun y => t • (fderiv ℝ f y - fderiv ℝ g y) :=
    funext fun y => (((hf.differentiable (by norm_num) y).hasFDerivAt.fun_sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).const_mul t).fderiv
  have d := (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x
  have e := (hg.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x
  have e2 : fderiv ℝ (fun y => t • (fderiv ℝ f y - fderiv ℝ g y)) x =
      t • (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x) :=
    ((d.hasFDerivAt.fun_sub e.hasFDerivAt).const_smul t).fderiv
  simp only [entries,eq,e2]
  rfl

def invS (r : ℝ) : FullJet → FullJet := S r⁻¹
theorem invS_smooth (r : ℝ) : ContDiff ℝ ∞ (invS r) := by
  unfold invS S
  fun_prop
theorem S_invS {r : ℝ} (hr : r ≠ 0) (z : FullJet) : S r (invS r z) = z := by
  simp [S,invS,inv_pow,hr,smul_inv_smul₀]
theorem recover_phys {r : ℝ} (hr : r ≠ 0) (h x : E) (a b c : FullJet) :
    phys ((((r,h),a),(x,b)),invS r (c-b)) = c := by
  change b + S r (invS r (c-b)) = c
  rw [S_invS hr,add_sub_cancel]

#print axioms entries_sub_scale
end PolarVolumes.Spatial

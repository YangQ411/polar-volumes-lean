import Results.FMetricLift
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


theorem ev_entry (x : U.dom) (u : Z4 → ℝ) (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x)
    (i j : Ix) :
    ev x (B i (D j (rlift u hu))) = OpenPath.matrix (Expo.complexHess u x) j i := by
  have hs := (hu x x.property).isSymmSndFDerivAt (by simp)
  have e : (2:ℂ)⁻¹ = ↑((2:ℝ)⁻¹) := by simp
  simp only [B,D,wir_apply,map_add,part_mul,part_cn,zero_mul,zero_add,map_mul,ev_cn,
    ev_second_rlift,e]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [OpenPath.matrix, Expo.complexHess, OpenPath.levi, Complex.mul_re, Complex.mul_im,
      hs (axis (0,1)) (axis (0,0)), hs (axis (1,1)) (axis (1,0)),
      hs (axis (1,0)) (axis (0,0)), hs (axis (1,1)) (axis (0,1)),
      hs (axis (1,0)) (axis (0,1)), hs (axis (1,1)) (axis (0,0))] <;> ring

#print axioms ev_entry
end PolarVolumes.LocalLift.Calabi
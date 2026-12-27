import Results.GCalabiControl
import Results.FMetricLip
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

open OpenPath Expo
theorem metric_moving (f L : Z4 → ℝ) (a : ℝ)
    (hf : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ f x)
    (hL : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ L x)
    (hD : ∀ x ∈ U.dom, 0 < determinant (complexHess f x))
    (he : ∀ x ∈ U.dom, Real.log (determinant (complexHess f x)) = L x - a * f x) :
    ∃ m : Metric U,
      (∀ (y : U.dom) i j, ev y (m.G i j) = OpenPath.matrix (complexHess f y) j i) ∧
      ∀ i j, m.P i j + cn (a:ℂ) * m.G i j = B i (D j (rlift L hL)) := by
  let u := fun y => L y - a * f y
  have hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x :=
    fun y h => (hL y h).sub (contDiffAt_const.mul (hf y h))
  obtain ⟨m,hg,hG,hp⟩ := metric_of_potential (U:=U) f u hf hu hD he
  have h : rlift L hL = rlift u hu + cn (a:ℂ) * rlift f hf := by
    apply fn_ext
    intro y
    simp [u]
  refine ⟨m,hG,?_⟩
  intro i j
  rw [hp,hg,h]
  simp only [D,B,map_add,wir_mul,wir_cn,zero_mul,zero_add]

theorem moving_entry_bound (P G : ℂ) (a K : ℝ) (ha : |a| ≤ 3)
    (hg : ‖G‖ ≤ K) (hp : ‖P + (a:ℂ) * G‖ ≤ K) : ‖P‖ ≤ 4*K := by
  have h := norm_sub_le (P + (a:ℂ)*G) ((a:ℂ)*G)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,hp,hg,mul_le_mul_of_nonneg_right ha (norm_nonneg G)]

#print axioms metric_moving
end PolarVolumes.LocalLift.Calabi

import Results.FCalabiBounds
import Results.HomogeneousBridge
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


open Sobolev Sobolev.Dirichlet

theorem part_bound (f : Fn U) (x : U.dom) (hf : star f = f) {C : ℝ}
    (hd : ∀ i, ‖ev x (D i f)‖ ≤ C) (p : Ix × Ix) :
    ‖ev x (part (axis p) f)‖ ≤ 2*C := by
  obtain ⟨i,j⟩ := p
  have hb : ‖ev x (B i f)‖ ≤ C := by
    have he := B_star i f
    rw [hf] at he
    rw [he,ev_star,norm_star]
    exact hd i
  fin_cases j
  · have e : ev x (part (axis (i,0)) f) = ev x (D i f) + ev x (B i f) := by
      simp only [D,B,wir_apply,map_add,map_mul,ev_cn]
      ring
    change ‖ev x (part (axis (i,0)) f)‖ ≤ _
    rw [e,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hd i) hb)
  · have e : ev x (part (axis (i,1)) f) = Complex.I * (ev x (D i f) - ev x (B i f)) := by
      simp only [D,B,wir_apply,map_add,map_mul,ev_cn]
      linear_combination ev x (part (axis (i,1)) f) * Complex.I_sq
    change ‖ev x (part (axis (i,1)) f)‖ ≤ _
    rw [e,norm_mul,Complex.norm_I,one_mul,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hd i) hb)

theorem gradient_bound (f : Fn U) (x : U.dom) (hf : star f = f) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ‖ev x (D i f)‖ ≤ C) :
    ‖fderiv ℝ (fn f) x‖ ≤ 8*C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have h (p : Ix × Ix) : ‖realVec z p‖ ≤ ‖z‖ := by
    rw [Real.norm_eq_abs,realVec]
    split
    · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z _)
    · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm z _)
  calc
    _ = ‖∑ p : Ix × Ix, realVec z p • fderiv ℝ (fn f) x (axis p)‖ := by
      conv_lhs => rw [decompose z,map_sum]
      simp only [map_smul]
    _ ≤ ∑ _ : Ix × Ix, ‖z‖ * (2*C) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_smul]
      exact mul_le_mul (h p) (part_bound f x hf hd p) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Ix]; ring

#print axioms gradient_bound
end PolarVolumes.LocalLift.Calabi
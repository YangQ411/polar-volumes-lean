import Results.PathFirst

noncomputable section
namespace PolarVolumes.Transverse.Input
open Area Filter Set MeasureTheory
open scoped Topology ContDiff
variable {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ p' : Plane → Plane}
    {t c : ℝ}

theorem first_increment (B : Primal K f₀ p₀) (A : Primal K f p)
    (h : First f₀ p p₀ t c) (hp : ∀ x, 0 < jacobian p' x) (ε d : ℝ) :
    First f₀ p' p₀ (t+ε) (c+d) ↔
      ∀ x, Real.log (jacobian p' x / jacobian p x) - ε * ricci f₀ p₀ x - d = 0 := by
  apply forall_congr'
  intro x
  have he := h x
  rw [Real.log_div (A.det_pos x).ne' (B.det_pos x).ne'] at he
  rw [Real.log_div (hp x).ne' (B.det_pos x).ne', Real.log_div (hp x).ne' (A.det_pos x).ne']
  constructor <;> intro hx <;> linarith

theorem second_increment (B : Primal K f₀ p₀) (A : Primal K f p)
    (h : Equation f f₀ p p₀ t c) (hp : ∀ x, 0 < jacobian p' x)
    (v : Plane → ℝ) (ε d : ℝ) :
    Equation (fun x => f x + v x) f₀ p' p₀ (t+ε) (c+d) ↔
      ∀ x, Real.log (jacobian p' x / jacobian p x) +
        3*(t+ε)*v x + 3*ε*(f x - f₀ x) - d = 0 := by
  apply forall_congr'
  intro x
  have he := h x
  rw [Real.log_div (A.det_pos x).ne' (B.det_pos x).ne'] at he
  rw [Real.log_div (hp x).ne' (B.det_pos x).ne', Real.log_div (hp x).ne' (A.det_pos x).ne']
  constructor <;> intro hx <;> linarith

theorem normalized_increment (T : Target K) (B : Primal K f₀ p₀) (A : Primal K f p)
    (h : Normalized f f₀ p₀) {v : Plane → ℝ} (hv : Integrable v (jacMeasure p₀)) :
    Normalized (fun x => f x + v x) f₀ p₀ ↔ (∫ x, v x ∂jacMeasure p₀) = 0 := by
  unfold Normalized at h ⊢
  rw [← B.jac_integral T (fun x => f x - f₀ x)] at h
  rw [← B.jac_integral T (fun x => f x + v x - f₀ x)]
  simp_rw [add_sub_right_comm (f _) (v _) (f₀ _)]
  rw [integral_add (A.diff_integrable T B) hv,h,zero_add]

#print axioms first_increment
#print axioms second_increment
#print axioms normalized_increment
end PolarVolumes.Transverse.Input

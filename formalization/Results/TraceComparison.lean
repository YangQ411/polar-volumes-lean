import Results.TraceAlgebra

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Filter Set Topology
open scoped ContDiff Matrix
variable {φ ψ : Plane → ℝ} {x v : Plane} {B K : ℝ}

def rotateH (φ : Plane → ℝ) (x v : Plane) : Plane :=
  ![-(Hess φ x 0 1 * v 0 + Hess φ x 1 1 * v 1),
    Hess φ x 0 0 * v 0 + Hess φ x 0 1 * v 1]

theorem trace_remainder (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (x v : Plane) :
    (lap φ ψ x * Q φ x v - Q ψ x v) * determinant φ x =
      Q ψ x (rotateH φ x v) := by
  have hd : determinant φ x ≠ 0 := (positive_det hφ hp x).2.ne'
  have h₁ : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  have h₂ : Hess ψ x 1 0 = Hess ψ x 0 1 := commute hψ x 0 1
  rw [lap]
  field_simp
  simp only [Q,rotateH,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,h₁,h₂,determinant]
  ring

theorem Q_nn (hp : Positive φ) (x v : Plane) : 0 ≤ Q φ x v := by
  by_cases h : v = 0
  · simp [Q,h]
  exact (hp x v h).le

theorem compare (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) (x v : Plane) :
    Q ψ x v ≤ lap φ ψ x * Q φ x v := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (show 0 < determinant φ x from (positive_det hφ hp x).2)
  rw [trace_remainder hφ hp hψ]
  exact Q_nn hq _ _

theorem reverse_trace (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) (x : Plane) :
    lap ψ φ x = determinant φ x / determinant ψ x * lap φ ψ x := by
  have hd : determinant φ x ≠ 0 := (positive_det hφ hp x).2.ne'
  have he : determinant ψ x ≠ 0 := (positive_det hψ hq x).2.ne'
  rw [lap,lap]
  field_simp
  ring

theorem form_bounds (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) (ht : lap φ ψ x ≤ B)
    (hd : determinant φ x / determinant ψ x ≤ K) (v : Plane) :
    (1/B) * Q ψ x v ≤ Q φ x v ∧ Q φ x v ≤ K*B * Q ψ x v := by
  have hB := (lap_pos hφ hp hψ hq x).trans_le ht
  constructor
  · rw [one_div,inv_mul_le_iff₀ hB]
    exact (compare hφ hp hψ hq x v).trans (mul_le_mul_of_nonneg_right ht (Q_nn hp x v))
  have he : lap ψ φ x ≤ K * B := by
    rw [reverse_trace hφ hp hψ hq]
    exact mul_le_mul hd ht (lap_pos hφ hp hψ hq x).le
      ((div_pos (show 0 < determinant φ x from (positive_det hφ hp x).2)
        (show 0 < determinant ψ x from (positive_det hψ hq x).2)).le.trans hd)
  exact (compare hψ hq hφ hp x v).trans (mul_le_mul_of_nonneg_right he (Q_nn hq x v))

theorem eigen_bounds (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) (ht : lap φ ψ x ≤ B)
    (hd : determinant φ x / determinant ψ x ≤ K) {r : ℝ}
    (hv : v ≠ 0) (he : hm φ x *ᵥ v = r • (hm ψ x *ᵥ v)) :
    1/B ≤ r ∧ r ≤ K*B := by
  have e : Q φ x v = r * Q ψ x v := by
    change v ⬝ᵥ (hm φ x *ᵥ v) = r * (v ⬝ᵥ (hm ψ x *ᵥ v))
    rw [he,dotProduct_smul,smul_eq_mul]
  have h := form_bounds hφ hp hψ hq ht hd v
  rw [e] at h
  exact ⟨le_of_mul_le_mul_right h.1 (hq x v hv),le_of_mul_le_mul_right h.2 (hq x v hv)⟩

#print axioms form_bounds
#print axioms eigen_bounds
end PolarVolumes.Gap.Trace
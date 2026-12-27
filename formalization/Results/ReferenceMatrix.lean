import Results.ReferenceFrame
import Results.InterpolationBound

noncomputable section
namespace PolarVolumes.TraceRef
open Finset Filter Topology Matrix
open Residual (M R W)
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] [DecidableEq ι]
    {N : Matrix ι J ℝ} {w : ℝ → ι → ℝ}
    {Q : ℝ → J → J → ℝ} {X : ℝ → J → ι → ℝ} {k : J} {t : ℝ} {d : J → ℝ}

theorem FrameAt.matrix_inverse (h : FrameAt N w Q X k t)
    (hd : ∀ a j, Q t a j = if j = a then d a else 0) :
    (M N (w t))⁻¹ = Matrix.diagonal d := by
  apply Matrix.inv_eq_right_inv
  ext j a
  rw [M, Matrix.mul_assoc, Matrix.mul_apply]
  have e (i : ι) : (N * Matrix.diagonal d) i a = w t i * X t a i := by
    rw [Matrix.mul_diagonal,h.diagonal hd a i]
  rw [Matrix.one_apply, ← h.dual.self_of_nhds a j]
  apply sum_congr rfl
  intro i _
  rw [e, W, Matrix.mul_diagonal, Matrix.transpose_apply]
  have hi := (h.pos i).ne'
  field_simp

theorem FrameAt.residual_eq (h : FrameAt N w Q X k t)
    (hd : ∀ a j, Q t a j = if j = a then d a else 0)
    (hp : ∀ a, 0 < d a) (i j : ι) :
    residual (w t) d (X t) i j = R N (w t) i j := by
  rw [Residual.entry N (w t) h.pos,h.matrix_inverse hd,residual]
  have hi := (h.pos i).ne'
  have hj := (h.pos j).ne'
  have e : kernel d (X t) i j * (w t i * w t j) =
      (N * Matrix.diagonal d * Nᵀ) i j := by
    rw [kernel,sum_mul,Matrix.mul_apply]
    apply sum_congr rfl
    intro a _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    have ha := (hp a).ne'
    field_simp
    linear_combination (w t j * X t a j) * h.diagonal hd a i +
      (N i a * d a) * h.diagonal hd a j
  apply (eq_div_iff (mul_ne_zero hi hj)).mpr
  rw [sub_mul,e]
  by_cases h' : i = j
  · subst j
    simp only [ite_true]
    field_simp
  · simp [h']


theorem FrameAt.matrix_bound (h : FrameAt N w Q X k t)
    (he : ∀ᶠ r in 𝓝 t, FrameAt N w Q X k r)
    (hd : ∀ a j, Q t a j = if j = a then d a else 0) (hp : ∀ a, 0 < d a)
    {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i j, |R N (w t) i j| ≤ C) (a : J) :
    |deriv (fun r => velocity Q r a a) t -
       ∑ j, (velocity Q t a j)^2 / d j| ≤ 2 * C * d a * d k :=
  h.fourth_bound he hd hp hc (fun i j => by rw [h.residual_eq hd hp]; exact hr i j) a

#print axioms FrameAt.matrix_bound
end PolarVolumes.TraceRef

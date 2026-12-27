import Results.OpenBlock
noncomputable section
namespace PolarVolumes.OpenPath
open scoped Matrix

theorem frame_ratio {G H A B : Block ℝ}
    (L R : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : matrix A = L * matrix G * R)
    (hH : matrix B = L * matrix H * R)
    (h : determinant G ≠ 0) (h' : determinant A ≠ 0) :
    determinant B / determinant A = determinant H / determinant G := by
  apply (div_eq_div_iff h' h).mpr
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, ← determinant_eq, hG, hH, Matrix.det_mul]
  ring

theorem frame_mixed {G H A B : Block ℝ}
    (L R : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : matrix A = L * matrix G * R)
    (hH : matrix B = L * matrix H * R)
    (h : determinant G ≠ 0) (h' : determinant A ≠ 0) :
    mixed A B / determinant A = mixed G H / determinant G := by
  have eq : matrix (plus A B) = L * matrix (plus G H) * R := by
    rw [matrix_add, matrix_add, hG,hH, Matrix.mul_add, Matrix.add_mul]
  have h₁ := frame_ratio L R hG eq h h'
  have h₂ := frame_ratio L R hG hH h h'
  rw [det_add,det_add,add_div,add_div,add_div,add_div,div_self h',div_self h] at h₁
  linarith

#print axioms frame_mixed
end PolarVolumes.OpenPath
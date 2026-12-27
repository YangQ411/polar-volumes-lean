import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace PolarVolumes.RealTrace

open Matrix
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n] {H G : Matrix n n ℝ}

/-- Put a positive definite real symmetric form in Euclidean coordinates. -/
theorem orthonormal_change (h : H.PosDef) :
    ∃ C : Matrix n n ℝ, IsUnit C ∧ Cᵀ * H * C = 1 := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU
  have hdet : IsUnit U.det := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
    rw [hU, Matrix.det_mul, Matrix.det_transpose] at hu
    exact isUnit_mul_self_iff.mp hu
  refine ⟨U⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det U).mpr hdet), ?_⟩
  rw [hU, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv U hdet,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_nonsing_inv U hdet]

/-- Congruence by one fixed matrix simultaneously normalizes the two forms.
The eigendirections are chosen only at the given pair of matrices. -/
theorem simultaneous_change (h : H.PosDef) (g : G.PosDef) :
    ∃ (B : Matrix n n ℝ) (d : n → ℝ), IsUnit B ∧ (∀ i, 0 < d i) ∧
      Bᵀ * H * B = 1 ∧ Bᵀ * G * B = diagonal d := by
  obtain ⟨C,hC,hH⟩ := orthonormal_change h
  have hg : (Cᵀ * G * C).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      g.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hC)
  let A : Matrix n n ℝ := Cᵀ * G * C
  let Q : Matrix n n ℝ := hg.1.eigenvectorUnitary
  have hq : Qᵀ * Q = 1 := by
    simpa only [Q,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hg.1.eigenvectorUnitary
  have hu : IsUnit Q := by
    have hx : IsUnit (Qᵀ * Q).det := by rw [hq, Matrix.det_one]; exact isUnit_one
    rw [Matrix.det_mul, Matrix.det_transpose] at hx
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_mul_self_iff.mp hx)
  have hd : Qᵀ * A * Q = diagonal hg.1.eigenvalues := by
    have ht := hg.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at ht
    exact ht
  have change (M : Matrix n n ℝ) :
      (C * Q)ᵀ * M * (C * Q) = Qᵀ * (Cᵀ * M * C) * Q := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨C * Q, hg.1.eigenvalues, hC.mul hu, hg.eigenvalues_pos, ?_, ?_⟩
  · rw [change, hH, Matrix.mul_one, hq]
  · rw [change]
    exact hd

#print axioms orthonormal_change
#print axioms simultaneous_change
end PolarVolumes.RealTrace

import Results.FMetricHermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Results.FCalabiBounds
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}

open OpenPath Expo
open scoped ComplexOrder

theorem block_positive_definite (A : OpenPath.Block ℝ) (ha : 0 < A.a) (hd : 0 < determinant A) :
    (OpenPath.matrix A).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [OpenPath.matrix,Complex.star_def]
  · intro z hz
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra! h
      apply hz
      funext i
      fin_cases i <;> simp [h]
    rw [Complex.lt_def]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.star_apply,Complex.zero_re,Complex.zero_im]
    constructor
    · exact OpenPath.positive A ha hd _ _ hne
    · simp [OpenPath.matrix,Complex.star_def,Complex.mul_re,Complex.mul_im]
      ring

theorem block_matrix_bounds {m C : ℝ} (hm : 0 < m) (A : OpenPath.Block ℝ)
    (ha : m ≤ A.a) (hd : m ≤ determinant A) (ht : blockTrace A ≤ C) (i j : Ix) :
    ‖OpenPath.matrix A i j‖ ≤ C := by
  have ha' := hm.trans_le ha
  have hd' := hm.trans_le hd
  unfold determinant at hd'
  unfold blockTrace at ht
  have hd₁ : 0 < A.d := by
    apply pos_of_mul_pos_right _ ha'.le
    nlinarith [sq_nonneg A.c,sq_nonneg A.e]
  have hC : 0 < C := by linarith
  have hu := mul_le_mul (show A.a ≤ C by linarith) (show A.d ≤ C by linarith) hd₁.le hC.le
  apply le_of_sq_le_sq _ hC.le
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  fin_cases i <;> fin_cases j <;> simp [OpenPath.matrix] <;>
    nlinarith [sq_nonneg A.c,sq_nonneg A.e]

#print axioms block_matrix_bounds
end PolarVolumes.LocalLift.Calabi
import Results.FMetricPositive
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
theorem paired_bounds {δ C : ℝ} (hδ : 0 < δ) (m : Metric U) (x : U.dom)
    (A : OpenPath.Block ℝ) (ha : δ ≤ A.a) (hd : δ ≤ determinant A) (htr : blockTrace A ≤ C)
    (he : ∀ i j, ev x (m.G i j) = OpenPath.matrix A j i) :
    (atM x m.G).PosDef ∧ (atM x m.H).PosDef ∧
    (∀ i j, ‖ev x (m.G i j)‖ ≤ C) ∧ (∀ i j, ‖ev x (m.H i j)‖ ≤ C / δ) := by
  let G := atM x m.G
  let H := atM x m.H
  have hg : G = (OpenPath.matrix A)ᵀ := Matrix.ext he
  have hG : G.PosDef := hg.symm ▸ (block_positive_definite A (hδ.trans_le ha) (hδ.trans_le hd)).transpose
  have hgh : G * H = 1 := by
    unfold G H atM
    rw [← map_mul,m.gh,map_one]
  have hH : H.PosDef := (Matrix.inv_eq_right_inv hgh) ▸ hG.inv
  have hsize (i j : Ix) : ‖G i j‖ ≤ C := by
    rw [hg, Matrix.transpose_apply]
    exact block_matrix_bounds hδ A ha hd htr j i
  have hdet : δ ≤ ‖G.det‖ := by
    rw [hg,Matrix.det_transpose,OpenPath.determinant_eq,Complex.norm_real,Real.norm_eq_abs]
    exact hd.trans (le_abs_self _)
  refine ⟨hG,hH,hsize,fun i j => ?_⟩
  change ‖H i j‖ ≤ _
  have heq : G.det • H = G.adjugate := by
    rw [← Matrix.one_mul H, ← Matrix.smul_mul, ← Matrix.adjugate_mul,Matrix.mul_assoc,hgh,Matrix.mul_one]
  apply (le_div_iff₀ hδ).mpr
  rw [mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hdet (norm_nonneg _))
  rw [← norm_mul,← smul_eq_mul,← Matrix.smul_apply,heq,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hsize] <;> exact hsize _ _

#print axioms paired_bounds
end PolarVolumes.LocalLift.Calabi
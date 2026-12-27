import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace PolarVolumes.LocalLift
open Matrix Filter Topology
open scoped MatrixOrder
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (L : Matrix m n ℝ) (S : Matrix m m ℝ)

/-- The real coefficient on the product of the complex coordinate planes.
Its inverse enters the lifted energy form. -/
def block : Matrix n n ℝ := 1 + Lᵀ * S * L

variable {D : Matrix m m ℝ}

/-- The determinant expression extends through singular radial Gram matrices. -/
theorem block_det (h : L * Lᵀ = D) :
    (block L S).det = (1 + D * S).det := by
  rw [block, det_one_add_mul_comm, ← Matrix.mul_assoc, h]

theorem block_intertwines (h : L * Lᵀ = D) :
    L * block L S = (1 + D * S) * L := by
  rw [block, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

theorem block_det_interior (h : L * Lᵀ = D) (hd : D.det ≠ 0) :
    (block L S).det = D.det * (D⁻¹ + S).det := by
  rw [block_det L S h, ← det_mul, Matrix.mul_add,
      Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hd)]

/-- The compressed inverse, including at zero radii. -/
theorem block_compression (h : L * Lᵀ = D) (hu : (1 + D * S).det ≠ 0) :
    L * (block L S)⁻¹ * Lᵀ = (1 + D * S)⁻¹ * D := by
  have hb : IsUnit (block L S).det := by
    rw [block_det L S h]
    exact isUnit_iff_ne_zero.mpr hu
  have hz : (1 + D * S) * (L * (block L S)⁻¹) = L := by
    rw [← Matrix.mul_assoc, ← block_intertwines L S h,
      Matrix.mul_nonsing_inv_cancel_right _ _ hb]
  calc
    _ = (1 + D * S)⁻¹ * ((1 + D * S) * (L * (block L S)⁻¹)) * Lᵀ := by
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)]
    _ = _ := by rw [hz, Matrix.mul_assoc, h]

/-- In the interior the inverse is the cotangent metric in label coordinates. -/
theorem block_compression_interior (h : L * Lᵀ = D) (hd : D.det ≠ 0)
    (hm : (D⁻¹ + S).det ≠ 0) :
    L * (block L S)⁻¹ * Lᵀ = (D⁻¹ + S)⁻¹ := by
  have hu : (1 + D * S).det ≠ 0 := by
    rw [← block_det L S h, block_det_interior L S h hd]
    exact mul_ne_zero hd hm
  have e : 1 + D * S = D * (D⁻¹ + S) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hd)]
  rw [block_compression L S h hu, e, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd)]

theorem block_pairing (h : L * Lᵀ = D) (hd : D.det ≠ 0)
    (hm : (D⁻¹ + S).det ≠ 0) (a b : m → ℝ) :
    (Lᵀ *ᵥ a) ⬝ᵥ ((block L S)⁻¹ *ᵥ (Lᵀ *ᵥ b)) =
      a ⬝ᵥ ((D⁻¹ + S)⁻¹ *ᵥ b) := by
  rw [Matrix.mulVec_transpose L a, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, block_compression_interior L S h hd hm]

/-- The complementary projection has Gram matrix equal to itself. -/
theorem block_projection (h : L * Lᵀ = D) (hd : D.det ≠ 0) :
    (1 - Lᵀ * D⁻¹ * L).PosSemidef := by
  have hs : Dᵀ = D := by rw [← h, Matrix.transpose_mul, Matrix.transpose_transpose]
  let P := Lᵀ * D⁻¹ * L
  have hp : Pᵀ = P := by
    unfold P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      hs, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hi : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ L Lᵀ, h,
      Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd)]
  have hc := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
    hp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at hc
  exact hc

theorem block_posDef (h : L * Lᵀ = D) (hd : D.det ≠ 0)
    (hm : (D⁻¹ + S).PosDef) : (block L S).PosDef := by
  have hg := hm.posSemidef.conjTranspose_mul_mul_same L
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul] at hg
  have hb := (block_projection L h hd).add hg
  rw [← add_assoc, sub_add_cancel] at hb
  refine hb.posDef_iff_det_ne_zero.mpr ?_
  change (block L S).det ≠ 0
  rw [block_det_interior L S h hd]
  exact mul_ne_zero hd hm.det_pos.ne'

set_option maxHeartbeats 800000 in
/-- Positive definiteness extends to the axes. The limiting radial Gram matrix
may be singular. Only the determinant of the cleared block must be nonzero. -/
theorem block_posDef_limit {ι : Type} {l : Filter ι} [l.NeBot]
    {A : ι → Matrix m n ℝ} {T : ι → Matrix m m ℝ} {d : ι → Matrix m m ℝ}
    (hA : Tendsto A l (𝓝 L)) (hT : Tendsto T l (𝓝 S))
    (h : L * Lᵀ = D) (hu : (1 + D * S).det ≠ 0)
    (hi : ∀ᶠ i in l, A i * (A i)ᵀ = d i ∧ (d i).det ≠ 0 ∧ ((d i)⁻¹ + T i).PosDef) :
    (block L S).PosDef ∧ (block L S)⁻¹.PosDef := by
  have hc : Continuous (fun p : Matrix m n ℝ × Matrix m m ℝ => block p.1 p.2) := by
    exact continuous_const.add ((continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst)
  have ht : Tendsto (fun i => block (A i) (T i)) l (𝓝 (block L S)) :=
    by
      have ht' := (hc.tendsto (L,S)).comp (hA.prodMk_nhds hT)
      exact ht'
  have hn : 0 ≤ block L S := by
    apply ge_of_tendsto ht
    filter_upwards [hi] with i hi'
    exact (block_posDef (A i) (T i) hi'.1 hi'.2.1 hi'.2.2).posSemidef.nonneg
  have hp := (Matrix.nonneg_iff_posSemidef.mp hn).posDef_iff_det_ne_zero.mpr
    ((block_det L S h).symm ▸ hu : (block L S).det ≠ 0)
  exact ⟨hp, hp.inv⟩

#print axioms block_det
#print axioms block_intertwines
#print axioms block_det_interior
#print axioms block_compression
#print axioms block_compression_interior
#print axioms block_pairing
#print axioms block_projection
#print axioms block_posDef
#print axioms block_posDef_limit

end PolarVolumes.LocalLift

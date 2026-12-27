import Results.FCalabiBounds
import Mathlib.Analysis.Matrix.Order
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 420000

variable {U : Patch}

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem contract_nonpos (H X : Matrix Ix Ix ℂ) (hh : H.PosDef)
    (he : ∀ w : Z4, (∑ i, ∑ j, w i * star (w j) * X i j).re ≤ 0) :
    (∑ i, ∑ j, H i j * X i j).re ≤ 0 := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.posSemidef.nonneg
  rw [hA,Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  have ht (k : Ix) : (∑ i, ∑ j, star (A k i) * A k j * X i j).re ≤ 0 := by
    simpa only [star_star] using he (fun i => star (A k i))
  simp_rw [show ∀ i, (∑ j, ∑ k, star (A k i) * A k j * X i j) =
      ∑ k, ∑ j, star (A k i) * A k j * X i j from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm,Complex.re_sum]
  exact Finset.sum_nonpos (fun k _ => ht k)

#print axioms contract_nonpos
end PolarVolumes.LocalLift.Calabi

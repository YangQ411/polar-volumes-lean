import Results.BoundaryComparison
import Results.WeakCoefficients

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

theorem det_add_order {A H : Mat₂} (ha : A.PosDef) (hh : H.PosSemidef) :
    A.det ≤ (A + H).det := by
  have hp : 0 < A 0 0 := by
    have hv := ha.dotProduct_mulVec_pos (show (Pi.single 0 1 : Plane) ≠ 0 by simp)
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hv
  have hn : 0 ≤ H 0 0 := by
    have hv := hh.dotProduct_mulVec_nonneg (Pi.single 0 1)
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hv
  have he : A 1 0 = A 0 1 := by
    have h := ha.isHermitian
    change Aᴴ = A at h
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact congrArg (fun m : Mat₂ => m 0 1) h
  let d : Plane := ![A 0 1,-A 0 0]
  have hc : 0 ≤ d ⬝ᵥ (H *ᵥ d) := by simpa using hh.dotProduct_mulVec_nonneg d
  have e : A 0 0 * ((A + H).det - A.det) =
      A 0 0 * H.det + A.det * H 0 0 + d ⬝ᵥ (H *ᵥ d) := by
    simp [Matrix.det_fin_two,he,d,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg hp.le hh.det_nonneg) (mul_nonneg ha.det_pos.le hn)) hc

theorem dual_det_order {K : Set Plane} (U V : Barrier K)
    (q : Plane) (hq : q ∈ interior K) {a b : ℝ} (ha : 0 < a)
    (h : ∀ d, a * dot (fderiv ℝ U.g q d) d ≤ b * dot (fderiv ℝ V.g q d) d) :
    a^2 * (fderiv ℝ U.g q).det ≤ b^2 * (fderiv ℝ V.g q).det := by
  have hu := dual_pos U q hq
  have hv := dual_pos V q hq
  have he : (b • dualMatrix V.g q - a • dualMatrix U.g q).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(hv.isHermitian.smul (show IsSelfAdjoint b from star_trivial _)).sub
        (hu.isHermitian.smul (show IsSelfAdjoint a from star_trivial _)),?_⟩
    intro d
    rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dual_eval,dual_eval,sub_nonneg]
    exact h d
  have hc := det_add_order (hu.smul ha) he
  rw [add_sub_cancel, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
    dualMatrix,dualMatrix,LinearMap.det_toMatrix',LinearMap.det_toMatrix'] at hc
  exact hc

#print axioms det_add_order
#print axioms dual_det_order
end PolarVolumes.LocalLift

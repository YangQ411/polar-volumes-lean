import Results.LiftEnergy
import Results.FacetLift
import Results.FacetTransfer
import Results.WeakExclusionFactor

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

def dualMatrix (g : Plane → Plane) (q : Plane) : Mat₂ :=
  LinearMap.toMatrix' (fderiv ℝ g q).toLinearMap

theorem dual_pos {K : Set Plane} (U : Barrier K) (q : Plane) (hq : q ∈ interior K) :
    (dualMatrix U.g q).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · have hg : ∀ᶠ x in 𝓝 q, HasFDerivAt U.u ((cotL ∘ U.g) x) x := by
      filter_upwards [isOpen_interior.eventually_mem hq] with x hx using U.grad x hx
    have hh (d e : Plane) : dot (fderiv ℝ U.g q d) e = dot (fderiv ℝ U.g q e) d :=
      second_derivative_symmetric_of_eventually_of_real hg
        (cotL.hasFDerivAt.comp q ((U.smooth q hq).differentiableAt (by simp)).hasFDerivAt)
        d e
    change (dualMatrix U.g q)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hj := hh (Pi.single i 1) (Pi.single j 1)
    fin_cases i <;> fin_cases j <;> simpa [dualMatrix,LinearMap.toMatrix'_apply,dot] using hj
  · intro v hv
    rw [star_trivial,dualMatrix,LinearMap.toMatrix'_mulVec,dotProduct_comm]
    simpa [dotProduct,Fin.sum_univ_two,dot] using U.positive q hq v hv

theorem linearPart_unit (T : Plane ≃ₗ[ℝ] Plane) : IsUnit (linearPart T).det := by
  rw [linearPart, LinearMap.det_toMatrix']
  exact T.isUnit_det'

theorem coordPos (T : Plane ≃ₗ[ℝ] Plane) {M N : Mat₂}
    (hm : M.PosDef) (h : M = (linearPart T)ᵀ * N * linearPart T) : N.PosDef := by
  have ha := linearPart_unit T
  have hn : N = ((linearPart T)⁻¹)ᵀ * M * (linearPart T)⁻¹ := by
    rw [h,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ ha,Matrix.transpose_one,Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ha,Matrix.mul_one]
  rw [hn,← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply hm.conjTranspose_mul_mul_same
  rw [linearPart_inv]
  intro x y hxy
  rw [linearPart,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at hxy
  exact T.symm.injective hxy

open Linearization.Model in
theorem energy_bridge {K s : Set Plane} (U : Barrier K) (T : Plane ≃ₗ[ℝ] Plane)
    (q₀ : Plane) (S : Plane → Mat₂) (hs : IsOpen s) (hk : s ∩ sector T q₀ ⊆ K)
    (hN : ∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T)
    (W : Plane → DualPlane →L[ℝ] ℂ)
    (hf : ∀ q ∈ interior K, ∀ α, ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α)
    (u : tests) :
    ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀),
      RegularAt T q₀ S (dualMatrix U.g) u.val u.val q ∧
      qPair (dualMatrix U.g) u.val u.val q = ‖W q (fderiv ℝ u.val q)‖^2 := by
  have hi : ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀), q ∈ interior K :=
    ae_mono (Measure.restrict_mono hk le_rfl) (Oscillation.ae_inside U.convex)
  filter_upwards [hi,ae_restrict_mem (hs.measurableSet.inter (sector_measurable T q₀))]
    with q hq hqs
  have hp := dual_pos U q hq
  have ht := (tests_smooth u).differentiable (by simp) q
  refine ⟨⟨ht,ht,(coordPos T hp (hN q hqs hq)).det_pos.ne',hN q hqs hq⟩,?_⟩
  have hh := hp.inv.isHermitian
  change ((dualMatrix U.g q)⁻¹)ᴴ = _ at hh
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have e : (dualMatrix U.g q)⁻¹ 1 0 = (dualMatrix U.g q)⁻¹ 0 1 :=
    congrArg (fun m : Mat₂ => m 0 1) hh
  rw [hf q hq,cotNorm_adjugate]
  simp only [qPair,baseGrad,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Gap.e,e]
  unfold dualMatrix
  ring

#print axioms dual_pos
#print axioms coordPos
#print axioms energy_bridge

end PolarVolumes.LocalLift

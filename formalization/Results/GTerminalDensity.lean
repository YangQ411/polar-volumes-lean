import Results.GPathSolved
import Results.CompactCriterion
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000


namespace JunctionScale
variable {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {c : ℝ}

theorem densities (P : Primal K f p) (B : Primal K f₀ p₀)
    (he : Equation f f₀ p p₀ 1 c) :
    (∀ x, jacobian p x = 9 * Real.exp (c - 3 * f x)) ∧
    (∀ x, jacobian p x = 9 * Real.exp (-3 * (f x - c/3))) ∧
    Equation (fun x => f x - c/3) f₀ p p₀ 1 0 := by
  have e (x : Plane) : jacobian p x = 9 * Real.exp (c - 3 * f x) := by
    simpa only [Sublevel.path,one_mul,sub_self,zero_mul,add_zero] using deshift P B he x
  refine ⟨e,?_,?_⟩
  · intro x
    rw [e,show c - 3 * f x = -3 * (f x - c/3) by ring]
  · intro x
    rw [he x]
    ring

theorem scaled_det (g : Plane → Plane) (y : Plane) (hd : DifferentiableAt ℝ g y) :
    (fderiv ℝ (fun x => (3:ℝ) • g x) y).det = 9 * (fderiv ℝ g y).det := by
  change (fderiv ℝ ((3:ℝ) • g) y).det = _
  rw [(hd.hasFDerivAt.const_smul (3:ℝ)).fderiv]
  change LinearMap.det ((3:ℝ) • (fderiv ℝ g y).toLinearMap) = _
  rw [LinearMap.det_smul]
  norm_num [Plane]

theorem compact_det (U : Barrier K) (h : ∀ x, jacobian U.q x = 9 * Real.exp (c - 3 * U.ψ x))
    (y : Plane) (hy : y ∈ interior K) :
    (fderiv ℝ (fun x => (3:ℝ) • U.g x) y).det =
      Real.exp (dot ((3:ℝ) • U.g y) y - (3 * U.u y + c)) := by
  have hg := U.smooth y hy
  have hj : jacobian U.q (U.g y) = (fderiv ℝ U.g y).det⁻¹ := by
    obtain ⟨e,he⟩ := U.equivalence (U.g y)
    rw [jacobian,(U.inverse_derivative _ e he).fderiv,ContinuousLinearEquiv.det_coe_symm,he,U.left y hy]
  have he : (fderiv ℝ U.g y).det = (9 * Real.exp (c - 3 * U.ψ (U.g y)))⁻¹ := by
    rw [← h, hj, inv_inv]
  have hd : dot ((3:ℝ) • U.g y) y - (3 * U.u y + c) = -(c - 3 * U.ψ (U.g y)) := by
    rw [Barrier.ψ,U.left y hy]
    simp [dot]
    ring
  rw [scaled_det _ _ (hg.differentiableAt (by simp)),he,hd,Real.exp_neg,mul_inv_rev]
  ring

#print axioms densities
#print axioms compact_det
end JunctionScale
end PolarVolumes.LocalLift

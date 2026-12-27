import Results.DGeoOperator
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}
open Transverse.Label
/-- The corrected Ricci logarithm after cancellation of all singular
label factors, defined on the closed body. -/
def cleared (v : ι → Vec) (F : Fan ι) (z : Plane) (h : Plane → ℝ) (k : Plane → Plane)
    (b : ℝ) (q : Plane) :=
  Real.log (Weight.disc v F z (fderiv ℝ k) q) -
    (dot (Reference.offsetGrad F z) q - Reference.offset v z q +
      ∑ i, (ℓ v z q i - 1)) - 3 * (dot (k q) q - h q - b)

theorem ricci_cleared (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (b : ℝ) (x : Plane) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    ricci (fun t => U.ψ t - b) U.q x = cleared v F z h k b (U.q x) := by
  intro U
  let q := U.q x
  let M := Weight.M v F z (fderiv ℝ k) q
  let D := ∏ i, ℓ v z q i
  have hq : q ∈ interior (body v z) := U.mem x
  have hD : 0 < D := Finset.prod_pos fun i _ => signs v F z hv hq i
  have hM : 0 < M.det := Weight.det_pos v F z (fderiv ℝ k) hv hd q hq
  have hdisc : Weight.disc v F z (fderiv ℝ k) q = 9 * D * M.det :=
    (Weight.spec v F z _ hv q hq).2
  have hj : jacobian U.q x = M.det⁻¹ := by
    obtain ⟨e,he⟩ := U.equivalence x
    rw [jacobian,(U.inverse_derivative x e he).fderiv,ContinuousLinearEquiv.det_coe_symm,he]
    change (fderiv ℝ (Weight.grad v F z k) q).det⁻¹ = _
    rw [Weight.hessian v F z k hv dk _ hq]
  have hg : x = Reference.g v F z q + k q := (U.right x).symm
  have hx : U.ψ x = dot (Reference.g v F z q) q - Reference.u v z q + (dot (k q) q - h q) := by
    change dot x q - (Reference.u v z q + h q) = _
    rw [hg]
    simp [dot]
    ring
  have hr := congrArg Real.log (exp_identity v F z hv (Reference.offset v z)
    (fun _ => Reference.offsetGrad F z) hq)
  rw [Real.log_exp,Real.log_mul hD.ne' (Real.exp_pos _).ne',Real.log_exp] at hr
  change _ = Real.log D + _ at hr
  unfold ricci
  dsimp only
  rw [hx,hj,div_inv_eq_mul,Real.log_mul (by positivity) hM.ne',
    Real.log_mul (by norm_num : (9:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp]
  change _ = cleared v F z h k b q
  rw [cleared,hdisc,Real.log_mul (by positivity) hM.ne',
    Real.log_mul (by norm_num : (9:ℝ) ≠ 0) hD.ne',Reference.exact_scale]
  simp only [Reference.g,dot,Pi.smul_apply,smul_eq_mul] at hr ⊢
  linarith

#print axioms ricci_cleared
end FluxJet
end PolarVolumes.LocalLift

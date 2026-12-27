import Results.FMetricMargin
import Results.GMetricNeighborhood
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)



include hv in
theorem corner_dot_II (a : LiftDomain v z s) (w : Z) :
    3 * dot (translate a.T (tau w)) a.q₀ =
      -(Real.log (radiusSq 0 w) + Real.log (radiusSq 1 w)) := by
  obtain ⟨h₀,h₁⟩ := a.patch.matchLabels 0
  simp [Residual.labels,hv,lift,dot,corner] at h₀ h₁
  rw [show dot (translate a.T (tau w)) a.q₀ = dot a.q₀ (translate a.T (tau w)) by
        simp [dot,mul_comm], pair_translate]
  simp only [dot,tau,radiusSq]
  have hA : a.T a.q₀ 0 = -(1/3:ℝ) := by linarith
  have hB : a.T a.q₀ 1 = -(1/3:ℝ) := by linarith
  rw [hA,hB]
  ring

include hv height dh dk hd hk in
theorem interior_volume_II (a : LiftDomain v z s) (x : Z)
    (hx : y x ∈ a.D) (hy : liftPoint a.T a.q₀ x ∈ interior (body v z)) :
    Real.log (determinant (basic a F 0 0 b x)) + refRicci a F b x =
      Real.log ((linearPart a.T).det ^ 2 * 9) - 3 * refPot a F b x := by
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
  let φ₀ := fun t => U.ψ t - b
  let w := coordinate a F x
  let X := translate a.T (tau w)
  have P₀ : Primal (body v z) φ₀ U.q := U.primal.shift b
  have hf₀ := TraceRef.smooth_primal U P₀
  have hw : ∀ i, 0 < ‖w i‖^2 := (dual_relation hv a 0 x hy).2
  have h0 : basic a F 0 0 b x = complexHess (model a.T a.q₀ φ₀) w :=
    basic_interior hv _ _ dh dk hd height hk b a x hx hy
  have hdet : determinant (complexHess (model a.T a.q₀ φ₀) w) =
      (linearPart a.T).det ^ 2 * jacobian U.q X / (radiusSq 0 w * radiusSq 1 w) :=
    (chart_determinant a.T a.q₀ hw (hf₀.contDiffAt.of_le (by simp)) P₀.grad P₀.jac).1
  obtain ⟨_,hρ,hf⟩ := refRicci_relation height hv dh dk hd hk b a x hy
  change refRicci a F b x = ricci φ₀ U.q X at hρ
  change refPot a F b x = φ₀ X - dot X a.q₀ at hf
  have hq : 0 < (linearPart a.T).det ^ 2 := sq_pos_of_ne_zero (linearPart_unit a.T).ne_zero
  have hj := P₀.det_pos X
  have hr : ∀ i, 0 < radiusSq i w := hw
  have h9 : (9:ℝ) ≠ 0 := by norm_num
  have hd' : 3 * dot X a.q₀ =
      -(Real.log (radiusSq 0 w) + Real.log (radiusSq 1 w)) := corner_dot_II hv a w
  rw [h0,hdet,hρ,hf,ricci,
    Real.log_div (mul_pos hq hj).ne' (mul_pos (hr 0) (hr 1)).ne',
    Real.log_mul hq.ne' hj.ne',Real.log_mul (hr 0).ne' (hr 1).ne',
    Real.log_div (mul_ne_zero h9 (Real.exp_pos _).ne') hj.ne',
    Real.log_mul h9 (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hq.ne' h9]
  linarith only [hd']

#print axioms interior_volume_II
end Expo
end PolarVolumes.LocalLift

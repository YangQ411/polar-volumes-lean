import Results.EExpoDensity
import Results.EExpoDual
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open Transverse.Label

theorem cancel_radii (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) {k : Plane → Plane}
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (w : Z) (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
    let zeta := coord (R a F k) w
    let x := U.g (liftPoint a.T a.q₀ w)
    (linearPart a.T).det ^ 2 * jacobian U.q x /
      (radiusSq 0 zeta * radiusSq 1 zeta) = density a F k w := by
  intro zeta x
  let q := liftPoint a.T a.q₀ w
  let M := Weight.M v F z (fderiv ℝ k) q
  have hq : U.q x = q := U.left _ hw
  have hj : jacobian U.q x = M.det⁻¹ := by
    obtain ⟨e,he⟩ := U.equivalence x
    rw [jacobian,(U.inverse_derivative x e he).fderiv,ContinuousLinearEquiv.det_coe_symm,he,
      hq,hU,Weight.hessian v F z k hv dk _ hw]
  have hi : ℓ v z q a.i = 3 * y w 0 := congrArg (fun t => 3 * t) (a.patch.incident (y w)).1
  have hh : ℓ v z q a.j = 3 * y w 1 := congrArg (fun t => 3 * t) (a.patch.incident (y w)).2
  let P := ∏ l ∈ rest a.i a.j, ℓ v z q l
  have hp : 0 < P := Finset.prod_pos fun i _ => signs v F z hv hw i
  have he : Weight.disc v F z (fderiv ℝ k) q = 9 * ((3 * y w 0) * ((3 * y w 1) * P)) * M.det := by
    rw [(Weight.spec v F z _ hv q hw).2,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a.i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨a.patch.distinct.symm,Finset.mem_univ a.j⟩),
      hi,hh]
    rfl
  have h₀ : 0 < y w 0 := by linarith [show 0 < ℓ v z q a.i from signs v F z hv hw a.i]
  have h₁ : 0 < y w 1 := by linarith [show 0 < ℓ v z q a.j from signs v F z hv hw a.j]
  have hm : 0 < M.det := Weight.det_pos v F z _ hv hd q hw
  let E (i : Fin 2) := Real.exp (1 + R a F k (y w) i)
  have e (i) : radiusSq i zeta = y w i * E i := coord_radius _ _ _
  rw [hj,e,e]
  change _ = (linearPart a.T).det^2 * 81 * P /
    (Weight.disc v F z (fderiv ℝ k) q * E 0 * E 1)
  rw [he]
  have hE (i) : 0 < E i := Real.exp_pos _
  have hE₀ := hE 0
  have hE₁ := hE 1
  field_simp
  ring

#print axioms cancel_radii
end Expo
end PolarVolumes.LocalLift

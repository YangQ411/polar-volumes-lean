import Results.EHermitianLog
import Results.EExpoFrame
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

theorem dual_relation (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) (k : Plane → Plane) (w : Z)
    (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
    Weight.grad v F z k (liftPoint a.T a.q₀ w) =
      (linearPart a.T)ᵀ *ᵥ tau (coord (R a F k) w) ∧ ∀ i, 0 < ‖coord (R a F k) w i‖^2 := by
  have hp (i) : 0 < y w i := by
    fin_cases i
    · exact (a.patch.incident (y w)).1 ▸ Residual.labels_pos v F z _ hw hv a.i
    · exact (a.patch.incident (y w)).2 ▸ Residual.labels_pos v F z _ hw hv a.j
  have he : tau (coord (R a F k) w) =
      (linearPart a.T.symm)ᵀ *ᵥ Weight.grad v F z k (liftPoint a.T a.q₀ w) := by
    funext i
    rw [tau,coord_radius,Real.log_mul (hp i).ne' (Real.exp_pos _).ne',Real.log_exp,
      liftPoint,transformed_grad hv a k hw]
    ring
  refine ⟨?_,fun i => by rw [coord_radius]; exact mul_pos (hp _) (Real.exp_pos _)⟩
  rw [he,Matrix.mulVec_mulVec,← Matrix.transpose_mul,← linearPart_inv,
    Matrix.nonsing_inv_mul _ (linearPart_unit a.T),Matrix.transpose_one,Matrix.one_mulVec]

#print axioms dual_relation
end Expo
end PolarVolumes.LocalLift

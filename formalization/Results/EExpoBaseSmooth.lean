import Results.EExpoBase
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

theorem base_smooth (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y) (b : ℝ)
    (w : Z) (hw : y w ∈ a.D) : ContDiffAt ℝ ∞ (base a F h k b) w := by
  have he : ∀ᶠ x in 𝓝 w, liftPoint a.T a.q₀ x ∈ body v z := by
    filter_upwards [y_smooth.continuous.continuousAt.eventually
      (a.patch.domain.mem_nhds hw)] with x hx using a.patch.mem ⟨hx,y_quadrant x⟩
  have hc := FluxJet.correction_smooth h k dh dk _ (lift_smooth _ _) he
  have hs : ContDiffAt ℝ ∞ (fun x => regularPart a h (y x)) w := by
    unfold regularPart
    refine ContDiffAt.add (ContDiffAt.sum (fun i hi => ?_)) hc
    have hm : ContDiffAt ℝ ∞ (fun p => Residual.labels v z (fromCorner a.T a.q₀ p) i) (y w) := by
      simp_rw [change_label hv]
      exact contDiffAt_const.add (cot ((chartRows F z a.T).row i)).contDiff.contDiffAt
    have hh := hm.comp w y_smooth.contDiffAt
    exact hh.mul (hh.log (a.patch.restPos (y w) ⟨hw,y_quadrant w⟩ i hi).ne')
  have hR := (R_spec hv dk a (x:=y w) ⟨hw,y_quadrant w⟩).1.comp w y_smooth.contDiffAt
  have hy := contDiffAt_pi.mp (y_smooth.contDiffAt (x:=w))
  exact (((((hy 0).add (hy 1)).add
    ((cotL.contDiff.contDiffAt.comp w hR).clm_apply y_smooth.contDiffAt)).sub hs).sub contDiffAt_const)

#print axioms base_smooth
end Expo
end PolarVolumes.LocalLift

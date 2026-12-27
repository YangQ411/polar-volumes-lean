import Results.EGeoChartBasis
import Results.EGeoChartZero
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet


def chartB (C : ChartBlock) (p : Z4 × ChartJet) : Matrix Idx Idx ℝ :=
  symB (fderiv ℝ (chartP C) p)

theorem chartB_symm (C : ChartBlock) (p : Z4 × ChartJet) : (chartB C p).IsHermitian := by
  ext i j
  simp [chartB,symB,add_comm]

theorem chartB_cont (C : ChartBlock) (p : Z4 × ChartJet)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) p.1) :
    ContinuousAt (chartB C) p := by
  have he := (chartP_smooth C p hc).continuousAt_fderiv (by simp)
  have hh (i j : Idx) :
      ContinuousAt (fun w => rawB (fderiv ℝ (chartP C) w) i j) p :=
    he.clm_apply (show ContinuousAt (fun _ => ((0,0,0,axisH i j) : Z4 × ChartJet)) p from continuousAt_const)
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((hh i j).add (hh j i)).div_const 2

theorem chartP_deriv (C : ChartBlock) (p : Z4 × ChartJet)
    (_hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) p.1)
    (H : Lifted.Hess Z4) (hs : ∀ a b, H a b = H b a) :
    fderiv ℝ (chartP C) p (0,0,0,H) = ∑ i, ∑ j, chartB C p i j * H (axis i) (axis j) :=
  symB_eval _ _ hs

theorem chartB_zero (C : ChartBlock) (x : Z4)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) x) (hs : (C x).IsHermitian) :
    chartB C (x,0) = C x := by
  have hr (i j : Idx) : rawB (fderiv ℝ (chartP C) (x,0)) i j = C x i j := by
    rw [rawB,Matrix.of_apply,chartP_zero_derivative C x hc]
    simp [axisH_apply]
  ext i j
  have he : C x j i = C x i j := by simpa using congrArg (fun M : Matrix Idx Idx ℝ => M i j) hs.eq
  rw [chartB,symB,Matrix.of_apply,hr,hr,he]
  ring

#print axioms chartP_deriv
#print axioms chartB_cont
#print axioms chartB_symm
#print axioms chartB_zero
end FluxJet
end PolarVolumes.LocalLift

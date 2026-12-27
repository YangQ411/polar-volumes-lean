import Results.EGeoChartP
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

scoped instance (priority := high) chartGradGroup : NormedAddCommGroup (Lifted.Grad Z4) := by infer_instance
scoped instance (priority := high) chartGradSpace : NormedSpace ℝ (Lifted.Grad Z4) := by infer_instance
scoped instance (priority := high) chartHessGroup : NormedAddCommGroup (Lifted.Hess Z4) := by infer_instance
scoped instance (priority := high) chartHessSpace : NormedSpace ℝ (Lifted.Hess Z4) := by infer_instance
scoped instance (priority := high) chartJetGroup : NormedAddCommGroup ChartJet := by infer_instance
scoped instance (priority := high) chartJetSpace : NormedSpace ℝ ChartJet := by infer_instance




theorem ordered_scale (M : Idx → Idx → ℝ) (t : ℝ) :
    ordered (t • M) (t • M) = (t*t) * ordered M M := by
  have hd (i) : diag (t • M) i = t * diag M i := by
    simp [diag,mul_add]
  rw [ordered,ordered,hd,hd,mul_sub,Finset.mul_sum]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem chartP_zero_derivative (C : ChartBlock) (x : Z4)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) x) (H : Lifted.Hess Z4) :
    fderiv ℝ (chartP C) (x,0) (0,0,0,H) =
      ∑ i, ∑ j, C x i j * H (axis i) (axis j) := by
  let J (i j : Idx) := ∑ k, C x i k * H (axis j) (axis k)
  let S := ∑ i, J i i
  let Q := ordered J J
  let a : Z4 × ChartJet := (x,0)
  let b : Z4 × ChartJet := (0,0,0,H)
  have hJ (t : ℝ) : chartJ C (a + t • b) = t • J := by
    funext i j
    change ∑ k, (fderiv ℝ (fun w => C w i k) (x+t • (0:Z4)) (axis j) *
      (0 + t • (0:Lifted.Grad Z4)) (axis k) + C (x+t • (0:Z4)) i k *
        (0+t • H) (axis j) (axis k)) = t * ∑ k, C x i k * H (axis j) (axis k)
    simp [Finset.mul_sum, mul_left_comm]
  have he : chartP C ∘ (fun t : ℝ => a + t • b) = fun t => t * S + t*t * Q := by
    funext t
    rw [Function.comp_apply,chartP,hJ,ordered_scale]
    simp [S,Q,Finset.mul_sum]
  have hv : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have hp := ((chartP_smooth C a hc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hv (by simp)
  rw [he] at hp
  have hs : HasDerivAt (fun t : ℝ => t * S + t*t * Q) S 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const S).add
      (((hasDerivAt_id' (0:ℝ)).mul (hasDerivAt_id' (0:ℝ))).mul_const Q)
  exact hp.unique hs

#print axioms chartP_zero_derivative
end FluxJet
end PolarVolumes.LocalLift

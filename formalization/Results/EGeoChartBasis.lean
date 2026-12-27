import Results.CMoveEnergy
import Results.EBanachNormalizeJet
import Results.EGeoDescend
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet


open Sobolev.Dirichlet

def axisH (i j : Idx) : Lifted.Hess Z4 := (rv i).smulRight (rv j)

theorem axisH_apply (i j a b : Idx) :
    axisH i j (axis a) (axis b) = (if a = i then (1:ℝ) else 0) * (if b = j then 1 else 0) := by
  change rv i (axis a) * rv j (axis b) = _
  simp [rv_eq,axis_single,Pi.single_apply,eq_comm]

theorem hess_decompose (H : Lifted.Hess Z4) :
    H = ∑ i, ∑ j, (H (axis i) (axis j)) • axisH i j := by
  ext x y
  have e : H x y = H (∑ i : Idx, realVec x i • axis i) (∑ j : Idx, realVec y j • axis j) := by
    rw [← decompose x,← decompose y]
  rw [e]
  simp only [map_sum,map_smul,sum_apply,smul_apply,axisH,
    ContinuousLinearMap.smulRight_apply,rv_eq,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def rawB (L : (Z4 × ChartJet) →L[ℝ] ℝ) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => L (0,0,0,axisH i j)

def symB (L : (Z4 × ChartJet) →L[ℝ] ℝ) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => (rawB L i j + rawB L j i)/2

theorem symB_eval (L : (Z4 × ChartJet) →L[ℝ] ℝ)
    (H : Lifted.Hess Z4) (hs : ∀ a b, H a b = H b a) :
    L (0,0,0,H) = ∑ i, ∑ j, symB L i j * H (axis i) (axis j) := by
  have he : (0,0,0,H) = ∑ i, ∑ j, H (axis i) (axis j) • ((0,0,0,axisH i j) : Z4 × ChartJet) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum]
    exact DFunLike.congr_fun (DFunLike.congr_fun (hess_decompose H) _) _
  rw [he]
  simp only [map_sum,map_smul,smul_eq_mul]
  let c (i j : Idx) := rawB L i j * H (axis i) (axis j)
  have eq (i j : Idx) : symB L i j * H (axis i) (axis j) = (c i j + c j i)/2 := by
    dsimp only [symB,Matrix.of_apply,c]
    rw [hs (axis j) (axis i)]
    ring
  simp_rw [eq,← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => c j i)]
  have hc : ∀ i j, H (axis i) (axis j) * L (0,0,0,axisH i j) = c i j := fun _ _ => mul_comm _ _
  simp_rw [hc]
  ring

#print axioms symB_eval
end FluxJet
end PolarVolumes.LocalLift

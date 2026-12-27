import Results.EBanachNormalizeJet
import Results.NormalizeWeak
import Results.NormalizeTransfer
import Results.ESpatialTransport
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter Lifted Schauder Schauder.Newton Sobolev
open scoped Topology ContDiff Matrix MatrixOrder Spatial
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
namespace ChartNorm
open Affine

def forward (S : M) : E →L[ℝ] Z4 :=
  fourEquiv.symm.toContinuousLinearMap.comp (lin S)
def backward (S : M) : Z4 →L[ℝ] E :=
  (lin S⁻¹).comp fourEquiv.toContinuousLinearMap

variable {S : M}

lemma right_inv (hs : S.PosDef) (x : Z4) : forward S (backward S x) = x := by
  have h := cancel hs.inv (fourEquiv x)
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_pos.ne')] at h
  simp only [forward,backward,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    h,ContinuousLinearEquiv.symm_apply_apply]

lemma left_inv (hs : S.PosDef) (x : E) : backward S (forward S x) = x := by
  simp only [forward,backward,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,cancel hs]

lemma expansion (S : M) (k : Fin 4) :
    forward S (unit k) = ∑ i : Fin 4, S i k • axis (index i) := by
  apply fourEquiv.injective
  have h : ∑ i, (lin S (unit k)) i • unit i = lin S (unit k) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr _
  simp only [forward,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,map_sum,map_smul,transfer_axis]
  simpa only [column] using h.symm

theorem contract {B : Matrix Idx Idx ℝ} (hs : S.PosDef)
    (hsq : S * S = B.submatrix index index) (H : Lifted.Hess Z4) :
    (∑ i, ∑ j, B i j * H (axis i) (axis j)) =
      ∑ k, H (forward S (unit k)) (forward S (unit k)) := by
  have he : Sᵀ = S := by simpa using hs.isHermitian.eq
  have hb (i j : Fin 4) : B (index i) (index j) = ∑ k, S i k * S j k := by
    change B.submatrix index index i j = (S * Sᵀ) i j
    rw [he,hsq]
  rw [← Equiv.sum_comp index]
  simp_rw [← Equiv.sum_comp index (fun j => _ * H _ (axis j)),hb,Finset.sum_mul]
  have hu (k : Fin 4) : H (forward S (unit k)) (forward S (unit k)) =
      ∑ i, ∑ j, S i k * S j k * H (axis (index i)) (axis (index j)) := by
    rw [expansion]
    simp only [map_sum,sum_apply,smul_apply,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hu]
  rw [Finset.sum_comm (f:=fun k i => ∑ j, S i k * S j k * H (axis (index i)) (axis (index j)))]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

#print axioms contract
end ChartNorm
end PolarVolumes.LocalLift

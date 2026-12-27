import Results.NormalizeCoeff
import Results.BoundaryPatch
import Results.LiftedEuclidean
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2800000

open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open Area Transverse Input MeasureTheory
open scoped Matrix
open PentagonToric (Vec)
def index : Fin 4 ≃ Idx := (finProdFinEquiv : Idx ≃ Fin 4).symm
def transfer (B : Z → Matrix Idx Idx ℝ) (w : E) : M :=
  (B (fourEquiv.symm w)).submatrix index index

lemma transfer_smooth {B : Z → Matrix Idx Idx ℝ} {z : Z} {V : Set Z}
    (h : SmoothCoeff V B) (hz : z ∈ V) : smooth (transfer B) (fourEquiv z) := by
  intro i j
  have hi := h z hz (index i) (index j)
  have hj : ContDiffAt ℝ ∞ (fun w => B w (index i) (index j))
      (fourEquiv.symm (fourEquiv z)) := by simpa using hi
  exact hj.comp _ fourEquiv.symm.contDiff.contDiffAt

lemma transfer_pos {B : Z → Matrix Idx Idx ℝ} {z : Z} (h : (B z).PosDef) :
    (transfer B (fourEquiv z)).PosDef := by
  unfold transfer
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact h.submatrix index.injective

lemma transfer_apply (z : Z) (i : Fin 4) :
    fourEquiv z i = realVec z (index i) := by
  fin_cases i <;> rfl

lemma transfer_axis (i : Fin 4) : fourEquiv (axis (index i)) = unit i := by
  ext j
  rw [transfer_apply,axis_single]
  simp [unit,EuclideanSpace.basisFun_apply,Pi.single_apply,
    eq_comm]

lemma transfer_gradient {g : E → ℝ} {z : Z} (hg : DifferentiableAt ℝ g (fourEquiv z))
    (i : Fin 4) :
    realGrad (g ∘ fourEquiv) z (index i) = dirD (unit i) g (fourEquiv z) := by
  unfold realGrad
  rw [fderiv_comp _ hg fourEquiv.differentiable.differentiableAt,ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,transfer_axis]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {A : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D s : Set Plane}
    (P : Patch v z A q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
    (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv P dk hd hU in
theorem patch_data (hs : IsOpen s)
    (hc : IsCompact (closure (domain A q₀ s)))
    (hm : MapsTo y (closure (domain A q₀ s)) D)
    {w : Z} (hw : w ∈ domain A q₀ s) :
    let a := transfer (inverseBlock (remainder v F z A q₀ i j k))
    let x₀ := fourEquiv w
    let V := fourEquiv.symm ⁻¹' domain A q₀ s
    smooth a x₀ ∧ (a x₀).PosDef ∧ V ∈ 𝓝 x₀ := by
  intro a x₀ V
  have hB := (P.geometry hv dk hd U hU hc hm).2.2
  have hp := P.positive hv dk hd U hU w (hm (subset_closure hw))
  have ho : IsOpen V := (domain_open A q₀ hs).preimage fourEquiv.symm.continuous
  have hx : x₀ ∈ V := by simpa [V,x₀] using hw
  exact ⟨transfer_smooth hB hw,transfer_pos (z:=w) (B:=inverseBlock
    (remainder v F z A q₀ i j k)) hp.inv,ho.mem_nhds hx⟩

#print axioms transfer_gradient
#print axioms patch_data
end PolarVolumes.Schauder.Newton.Affine
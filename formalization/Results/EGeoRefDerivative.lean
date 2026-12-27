import Results.EGeoRefMove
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
theorem increment_interior (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (0:Plane → Plane)) y)
    {q : Plane} (hq : q ∈ interior (body v z)) :
    HasFDerivAt (refIncrement v F z q) (ContinuousLinearMap.id ℝ Plane) 0 := by
  let L : Plane →L[ℝ] Plane := (Matrix.toLin' (invM v F z 0 q)).toContinuousLinearMap
  have he : HasFDerivAt (refMove v F z q) L 0 := L.hasFDerivAt.const_add q
  have hf : HasFDerivAt (Reference.g v F z) (fderiv ℝ (Reference.g v F z) q)
      (refMove v F z q 0) := by
    rw [refMove_zero]
    exact ((Reference.smooth v F z hv q hq).differentiableAt (by simp)).hasFDerivAt
  have hm := (hf.comp 0 he).sub_const (Reference.g v F z q)
  have hc : (fderiv ℝ (Reference.g v F z) q).comp L = ContinuousLinearMap.id ℝ Plane :=
    ContinuousLinearMap.ext fun b => refMove_inv hv hd hq b
  rw [hc] at hm
  refine hm.congr_of_eventuallyEq ?_
  filter_upwards [he.continuousAt.eventually (isOpen_interior.eventually_mem
    (show refMove v F z q 0 ∈ interior (body v z) by simpa))] with b hb
  have hp (i : ι) : 0 < 1 + beta v F z 0 i q b := by
    have ht := signs v F z hv hb i
    rw [refMove,label_shift hv] at ht
    exact pos_of_mul_pos_right ht (signs v F z hv hq i).le
  simp only [Function.comp_apply,(refIncrement_eq hv hq hp).2,add_sub_cancel_left]

#print axioms increment_interior
end FluxJet
end PolarVolumes.LocalLift

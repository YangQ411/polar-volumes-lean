import Results.EGeoRefRegular
import Results.EGeoRefDerivative
import Results.EGeoRefFinite
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

open Transverse.Label ContinuousLinearMap

theorem increment_at_zero {q : Plane} (hq : refRegular v F z q) :
    ContDiffAt ℝ ∞ (Function.uncurry (refIncrement v F z)) (q,0) :=
  increment_smooth hq (move_regular hq).self_of_nhds.2

theorem increment_closed (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hd : ∀ y ∈ body v z, refRegular v F z y)
    (V : Barrier (body v z)) {q : Plane} (hq : q ∈ body v z) :
    HasFDerivAt (refIncrement v F z q) (ContinuousLinearMap.id ℝ Plane) 0 := by
  let G := Function.uncurry (refIncrement v F z)
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  let B (y : Plane) := fderiv ℝ G (y,0) ∘L L
  have H (y : Plane) (hy : y ∈ body v z) : HasFDerivAt (refIncrement v F z y) (B y) 0 := by
    have h : HasFDerivAt (fun b : Plane => (y,b)) L 0 :=
      (hasFDerivAt_const y 0).prodMk (hasFDerivAt_id (𝕜:=ℝ) (0:Plane))
    exact (((increment_at_zero (hd y hy)).differentiableAt (by simp)).hasFDerivAt.comp 0 h)
  have he (y : Plane) (hy : y ∈ interior (body v z)) : B y = ContinuousLinearMap.id ℝ Plane :=
    (H y (interior_subset hy)).unique (increment_interior hv hd hy)
  have hc : ContinuousAt B q := by
    have hc₁ : ContinuousAt (fderiv ℝ G) (q,0) :=
      (increment_at_zero (hd q hq)).continuousAt_fderiv (by simp)
    have hc₂ : ContinuousAt (fun x : Plane => (x,(0:Plane))) q :=
      continuousAt_id.prodMk continuousAt_const
    have hc₃ : ContinuousAt (fun y : Plane => fderiv ℝ G (y,0)) q :=
      hc₁.tendsto.comp hc₂.tendsto
    exact hc₃.clm_comp (show ContinuousAt (fun _ => L) q from continuousAt_const)
  have := dense_inside V hq
  have ht : B q = ContinuousLinearMap.id ℝ Plane :=
    tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=interior (body v z))))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy using (he y hy).symm))
  exact ht ▸ H q hq

#print axioms increment_closed
end FluxJet
end PolarVolumes.LocalLift

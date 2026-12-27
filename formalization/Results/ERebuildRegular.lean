import Results.ERebuildValue
import Results.ERebuildTransfer
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Rebuild
open Transverse.Label
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

theorem regular_smooth (v : ι → Vec) (F : Fan ι) (z : Plane) :
    ContDiff ℝ ∞ (regularPart v F z) := by
  have ha : ContDiff ℝ ∞ (Reference.offset v z) :=
    ContDiff.sum fun i _ => contDiff_const.mul (smooth ⟨_,label_poly v z i⟩)
  exact ((cot (Reference.offsetGrad F z)).contDiff.sub ha).add (ContDiff.sum
    fun i _ => (smooth ⟨_,label_poly v z i⟩).sub contDiff_const)

theorem smooth_correction (v : ι → Vec) (F : Fan ι) (z : Plane)
    (k G : Plane → Plane) (R : ι → Plane → ℝ) (b : ℝ) (u : Plane → ℝ)
    {q : Plane} (dk : ContDiffAt ℝ ∞ k (G q)) (dg : ContDiffAt ℝ ∞ G q)
    (hr : ∀ i, ContDiffAt ℝ ∞ (R i) (G q)) (hp : ∀ i, 0 < R i (G q))
    (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ ∞ (newGrad F z k G R) q ∧
    ContDiffAt ℝ ∞ (remainder v F z k G R b u) q := by
  have hl (i) : ContDiffAt ℝ ∞ (fun t => Real.log (R i (G t))) q :=
    ((hr i).log (hp i).ne').comp q dg
  have hk : ContDiffAt ℝ ∞ (fun t => k (G t)) q := dk.comp q dg
  have hd : ContDiffAt ℝ ∞ (newGrad F z k G R) q :=
    hk.sub ((contDiffAt_const (c:=(1/3:ℝ))).smul
      (ContDiffAt.sum fun i _ => (hl i).smul (contDiffAt_const (c:=normal F z i))))
  have hs := (regular_smooth v F z).contDiffAt (x:=q)
  have hs' := ((regular_smooth v F z).contDiffAt (x:=G q)).comp q dg
  have ht := (cotL.contDiff.contDiffAt.comp q hd).clm_apply contDiffAt_id
  have hw := (cotL.contDiff.contDiffAt.comp q hk).clm_apply dg
  exact ⟨hd,((((ht.sub hw).add contDiffAt_const).sub (hu.contDiffAt.comp q dg))).add
    (((hs.sub hs').sub (ContDiffAt.sum fun i _ => hl i)).div_const 3)⟩

#print axioms smooth_correction
end Rebuild
end PolarVolumes.LocalLift

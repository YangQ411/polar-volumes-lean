import Results.EGeoRefForce
import Results.EGeoRefRegular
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

theorem base_smooth {q : Plane} (hq : refRegular v F z q) (b : ℝ) :
    ContDiffAt ℝ ∞ (cleared v F z 0 0 b) q := by
  have hs := (inv_smooth v F z 0 (zero_smooth _) hq).1
  have ha := hs.log (show (Weight.disc v F z (fderiv ℝ (0:Plane → Plane)) q) ≠ 0 from hq.ne')
  have hc : ContDiffAt ℝ ∞ (Reference.offset v z) q :=
    ContDiffAt.sum fun i _ => contDiffAt_const.mul (smooth ⟨_,label_poly v z i⟩).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun y => ∑ i, (ℓ v z y i - 1)) q :=
    ContDiffAt.sum fun i _ => (smooth ⟨_,label_poly v z i⟩).contDiffAt.sub contDiffAt_const
  have hd₁ := (cot (Reference.offsetGrad F z)).contDiff.contDiffAt (x:=q) (n:=∞)
  have hd₂ := (cot (0:Plane)).contDiff.contDiffAt (x:=q) (n:=∞)
  exact (ha.sub ((hd₁.sub hc).add hr)).sub (contDiffAt_const.mul
    ((hd₂.sub contDiffAt_const).sub contDiffAt_const))

theorem ref_origin (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z))
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y) :
    let B := Reference.barrier v F z T height hv
    let V := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.compact
    V.q = B.q ∧ V.ψ = B.ψ := by
  intro B V
  have hg : V.g = B.g := by
    change Weight.grad v F z (fun _ => 0) = Reference.g v F z
    funext p
    simp [Weight.grad]
  have eq : V.q = B.q := by
    funext p
    rw [← V.left _ (B.mem p),hg,B.right]
  refine ⟨eq,?_⟩
  funext x
  change dot x (V.q x) - (Reference.u v z (V.q x) + 0) = dot x (B.q x) - Reference.u v z (B.q x)
  rw [eq,add_zero]

#print axioms base_smooth
#print axioms ref_origin
end FluxJet
end PolarVolumes.LocalLift

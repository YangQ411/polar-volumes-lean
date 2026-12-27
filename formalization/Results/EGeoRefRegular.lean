import Results.EGeoRefBeta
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
abbrev refRegular (v : ι → Vec) (F : Fan ι) (z : Plane) (q : Plane) :=
  0 < Weight.disc v F z (fderiv ℝ (0:Plane → Plane)) q

theorem zero_smooth (q : Plane) : ContDiffAt ℝ ∞ (0:Plane → Plane) q := contDiffAt_const

theorem increment_smooth {p : Plane × Plane} (hp : refRegular v F z p.1)
    (hb : ∀ i, 0 < 1 + beta v F z 0 i p.1 p.2) :
    ContDiffAt ℝ ∞ (Function.uncurry (refIncrement v F z)) p := by
  refine (contDiffAt_const (c:=(1/3:ℝ))).smul ?_
  apply ContDiffAt.sum
  intro i _
  have h := beta_smooth (q:=Prod.fst) (h:=Prod.snd) (x:=p) (zero_smooth _) hp i
    contDiffAt_fst contDiffAt_snd
  exact (((contDiffAt_const (c:=(1:ℝ))).add h).log (hb i).ne').smul contDiffAt_const

theorem move_smooth {p : Plane × Plane} (hp : refRegular v F z p.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (refMove v F z)) p := by
  exact contDiffAt_fst.add (smooth_action (invM v F z 0)
    (inv_smooth v F z 0 (zero_smooth _) hp).2 contDiffAt_fst contDiffAt_snd)

theorem move_regular {q : Plane} (hq : refRegular v F z q) :
    ∀ᶠ p in 𝓝 (q,(0:Plane)), refRegular v F z p.1 ∧
      ∀ i, 0 < 1 + beta v F z 0 i p.1 p.2 := by
  have hp : ContinuousAt (fun p : Plane × Plane => Weight.disc v F z (fderiv ℝ (0:Plane → Plane)) p.1)
      (q,0) := by
    have h : ContinuousAt (Weight.disc v F z (fderiv ℝ (0:Plane → Plane))) q :=
      (inv_smooth v F z 0 (zero_smooth _) hq).1.continuousAt
    exact h.tendsto.comp (show ContinuousAt (@Prod.fst Plane Plane) (q,0) from continuousAt_fst).tendsto
  refine (hp.eventually (lt_mem_nhds hq)).and (eventually_all.mpr fun i => ?_)
  have h := beta_smooth (q:=Prod.fst) (h:=Prod.snd) (x:=(q,(0:Plane))) (zero_smooth _) hq i
    contDiffAt_fst contDiffAt_snd
  apply ((contDiffAt_const (c:=(1:ℝ))).add h).continuousAt.eventually
  apply lt_mem_nhds
  simp [beta,dot]

#print axioms increment_smooth
#print axioms move_smooth
#print axioms move_regular
end FluxJet
end PolarVolumes.LocalLift

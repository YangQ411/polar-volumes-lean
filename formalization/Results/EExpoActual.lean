import Results.EExpoComplex
import Results.EExpoFields
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath
def entry (f : Z → Z) (u : Z → ℝ) (b c : Z) (x : Z) :=
  fderiv ℝ u x (K f b c x) + fderiv ℝ (fderiv ℝ u) x (J f x b) (J f x c)

def actual (f : Z → Z) (u : Z → ℝ) (x : Z) : OpenPath.Block ℝ :=
  let a := axis (0,0)
  let b := axis (0,1)
  let c := axis (1,0)
  let d := axis (1,1)
  ⟨1/4 * (entry f u a a x + entry f u b b x),1/4 * (entry f u c c x + entry f u d d x),
   1/4 * (entry f u a c x + entry f u b d x),1/4 * (entry f u a d x - entry f u b c x)⟩

theorem actual_eq {f g : Z → Z} {x : Z} (h : InverseJet f x g)
    {u : Z → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    actual f u x = complexHess (u ∘ g) (f x) := by
  simp only [actual,entry,complexHess,levi,h.pullback hu]

theorem entry_smooth {f : Z → Z} {x : Z} (hf : Regular f x)
    {u : Z → ℝ} (hu : ContDiffAt ℝ ∞ u x) (b c : Z) :
    ContDiffAt ℝ ∞ (entry f u b c) x := by
  have d := hu.fderiv_right (m:=∞) (by simp)
  have e := d.fderiv_right (m:=∞) (by simp)
  have h (a : Z) : ContDiffAt ℝ ∞ (fun y => J f y a) x := (J_smooth hf).clm_apply contDiffAt_const
  exact (d.clm_apply (K_smooth hf b c)).add ((e.clm_apply (h b)).clm_apply (h c))

def SmoothBlock (B : Z → OpenPath.Block ℝ) (x : Z) : Prop :=
  ContDiffAt ℝ ∞ (fun y => (B y).a) x ∧ ContDiffAt ℝ ∞ (fun y => (B y).d) x ∧
  ContDiffAt ℝ ∞ (fun y => (B y).c) x ∧ ContDiffAt ℝ ∞ (fun y => (B y).e) x

theorem actual_smooth {f : Z → Z} {x : Z} (hf : Regular f x)
    {u : Z → ℝ} (hu : ContDiffAt ℝ ∞ u x) : SmoothBlock (actual f u) x := by
  have he := entry_smooth hf hu
  exact ⟨contDiffAt_const.mul ((he _ _).add (he _ _)),
    contDiffAt_const.mul ((he _ _).add (he _ _)),
    contDiffAt_const.mul ((he _ _).add (he _ _)),
    contDiffAt_const.mul ((he _ _).sub (he _ _))⟩

theorem SmoothBlock.det {B : Z → OpenPath.Block ℝ} {x : Z} (h : SmoothBlock B x) :
    ContDiffAt ℝ ∞ (fun y => determinant (B y)) x :=
  ((h.1.mul h.2.1).sub (h.2.2.1.pow 2)).sub (h.2.2.2.pow 2)

#print axioms actual_eq
#print axioms actual_smooth
end Expo
end PolarVolumes.LocalLift

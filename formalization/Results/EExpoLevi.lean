import Results.EExpoFields
import Results.DInverseRealize
import Results.EExpoComplex
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath

variable {X K : Type} [TopologicalSpace K] [DiscreteTopology K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ}

def combineLevi {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : Z → Z → X →L[ℝ] Y) : OpenPath.Block (X →L[ℝ] Y) :=
  let a := axis (0,0)
  let b := axis (0,1)
  let c := axis (1,0)
  let d := axis (1,1)
  ⟨(1/4:ℝ) • (M a a + M b b), (1/4:ℝ) • (M c c + M d d),
      (1/4:ℝ) • (M a c + M b d),(1/4:ℝ) • (M a d - M b c)⟩

theorem combineAt (M : Z → Z → X →L[ℝ] X0 w id)
    (k : X) (x : K) (H : Hess Z) (h : ∀ a b, val (M a b k) x = H a b) :
    atInc (w:=w) (p:=id) (X:=X) (combineLevi (X:=X) (Y:=X0 w id) M) k x =
      levi (axis (0,0)) (axis (0,1)) (axis (1,0)) (axis (1,1)) H := by
  let a := axis (0,0)
  let b := axis (0,1)
  let c := axis (1,0)
  let d := axis (1,1)
  change (⟨1/4 * (val (M a a k) x + val (M b b k) x),
    1/4 * (val (M c c k) x + val (M d d k) x),1/4 * (val (M a c k) x + val (M b d k) x),
    1/4 * (val (M a d k) x - val (M b c k) x)⟩ : OpenPath.Block ℝ) = _
  simp only [h]
  rfl

theorem levi_field [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (f : I → Z → Z) (hf : ∀ i x, x ∈ closure (A.U i) → Regular (f i) x) :
    ∃ T : OpenPath.Block (A.TwoSpace α →L[ℝ] X0 (A.weight α) id),
      ∀ (k : A.TwoSpace α) (x : A.Site) (g : Z → Z), InverseJet (f x.i) x.x g →
        atInc T k x = complexHess ((jetValue k ∘ A.proj x.i) ∘ g) (f x.i x.x) := by
  choose M hM using entry_field H ha hl f hf
  refine ⟨combineLevi (X:=A.TwoSpace α) (Y:=X0 (A.weight α) id) M,?_⟩
  intro k x g hg
  unfold complexHess
  exact combineAt (X:=A.TwoSpace α) (w:=A.weight α) M k x _ (fun u v => hM u v k x g hg)

#print axioms levi_field
end Expo
end PolarVolumes.LocalLift

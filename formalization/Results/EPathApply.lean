import Results.ERatioFlow
import Results.EPathData
import Results.EPathRecover
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

open Continuation

def nonlinear (j : Route) (t : ℝ)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α) (g : A.ZeroSpace α) :=
  pathResidual (ratioLog L Q) (A.inclusion α) n (A.inclusion α a) g
    (Continuation.slope j * t) (Continuation.slope j)

theorem branch_data (j : Route) (t : ℝ)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α) (g : A.ZeroSpace α)
    (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ))
    (hb : ∀ u d, B (u,d) = (L u + (Continuation.slope j*t) • A.inclusion α u -
      d • A.inclusion α a,n u)) :
    ∃ u, flowData (nonlinear j t L Q n a g) n g B u := by
  unfold nonlinear
  exact ratio_flow (X:=A.TwoSpace α) (w:=A.weight α) (p:=A.point) L Q
    (A.inclusion α) n (A.inclusion α a) g (Continuation.slope j*t) (Continuation.slope j) B hb

#print axioms branch_data
end PolarVolumes.LocalLift

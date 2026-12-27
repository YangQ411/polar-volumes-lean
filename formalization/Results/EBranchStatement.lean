import Results.EPathApply
import Results.EPathForce
import Results.ERebuildJet
import Results.EBanachAmbient
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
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

open Continuation FluxJet

def permitted (j : Route) (t : ℝ) := {ε : ℝ | t + ε ∈ allowed j}

def smoothConsequences (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (k : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane)
    (j : Route) (s c : ℝ) (u : A.TwoSpace α) : Prop :=
  let f' := fun x => f x + jetValue u (p x)
  let p' := move (displacement v F z k u) ∘ p
  (∀ i, ContDiffOn ℝ ∞ (jetValue u ∘ A.proj i) (A.U i)) ∧
  (∃ w, ContDiff ℝ ∞ w ∧ EqOn w (jetValue u) (body v z)) ∧
  Primal (body v z) f' p' ∧ Normalized f' φ₀ p₀ ∧ onPath j f' φ₀ p' p₀ s c ∧
  Reconstructed height hv T.target f' p'

def OpenAt (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀) (A : Cover I Z4 Plane) (α : ℝ)
    (k : Plane → Plane) (f : Plane → ℝ) (p : Plane → Plane)
    (j : Route) (t c : ℝ) : Prop :=
  ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α) (g : A.ZeroSpace α)
    (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
    inverseData v F z k p p₀ (Continuation.slope j * t) L Q n a B C ∧
    ChartSmooth g ∧ (∀ x, descend g (p x) = parameter j f φ₀ p₀ x) ∧
    let D := nonlinear j t L Q n a g
    (∀ᶠ u in 𝓝 (0:A.TwoSpace α),
      let f' := fun x => f x + jetValue u (p x)
      let p' := move (displacement v F z k u) ∘ p
      (∀ q ∈ body v z, 0 < 1 + descend (L u + Q u u) q) ∧ Primal (body v z) f' p' ∧
      ∀ ε d, (D (ε,u,d)).1 = 0 ↔ onPath j f' φ₀ p' p₀ (t+ε) (c+d)) ∧
    ∃ u : ℝ → A.TwoSpace α × ℝ, flowData D n g B u ∧
      ∀ᶠ ε in 𝓝[permitted j t] 0,
        t+ε ∈ allowed j ∧ ContDiffAt ℝ ∞ u ε ∧ D (ε,u ε) = 0 ∧ n (u ε).1 = 0 ∧
        (∀ q ∈ body v z, 0 < 1 + descend (L (u ε).1 + Q (u ε).1 (u ε).1) q) ∧
        smoothConsequences height hv T k f p j (t+ε) (c+(u ε).2) (u ε).1

theorem ratio_eq (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α)) :
    fluxLog L Q = ratioLog L Q := rfl

#print axioms OpenAt
#print axioms ratio_eq
end PolarVolumes.LocalLift

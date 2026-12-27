import Results.EBranchStatement
import Results.DInverseStart
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

open Continuation
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

def SuppliedStages (T : PathData (body v z) φ₀ p₀) (A : Cover I Z4 Plane) (α : ℝ) : Prop :=
  ∀ (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (b : ℝ),
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f φ₀ p₀ →
      (∀ t ∈ Icc (0:ℝ) 1, ∀ c, First φ₀ U.q p₀ t c →
        OpenAt height hv T A α k f U.q .first t c) ∧
      (∀ c, First φ₀ U.q p₀ 1 c → c = 0 ∧ Equation f φ₀ U.q p₀ 0 0 ∧
        OpenAt height hv T A α k f U.q .second 0 0) ∧
      (∀ t ∈ Ico (0:ℝ) 1, ∀ c, Equation f φ₀ U.q p₀ t c →
        OpenAt height hv T A α k f U.q .second t c)

def PolygonOpenness (z : Plane) : Prop :=
  ∃ (J : Type) (_ : Finite J) (A : Cover J Z4 Plane) (_ : Genuine v z A)
    (f₀ : Plane → ℝ) (p : Plane → Plane) (T : PathData (body v z) f₀ p),
    EntropyReference height hv T.target f₀ p ∧ First f₀ p p 0 0 ∧ Normalized f₀ f₀ p ∧
    ∀ α : ℝ, 0 < α → α < 1 →
      OpenAt height hv T A α (fun _ => 0) f₀ p .first 0 0 ∧
      SuppliedStages height hv T A α

#print axioms SuppliedStages
#print axioms PolygonOpenness
end PolarVolumes.LocalLift

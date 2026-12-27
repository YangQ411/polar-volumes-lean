import Results.FPathPolygon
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


variable (hz : z ∈ interior F.body)
variable (T : PathData (body v z) φ₀ p₀) {A : Cover I Z4 Plane} {α : ℝ}
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (hr : EntropyReference height hv T.target φ₀ p₀)

def PathIISolved (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀) (t : ℝ) : Prop :=
  ∃ (f : Plane → ℝ) (p : Plane → Plane) (c : ℝ),
    Primal (body v z) f p ∧ Normalized f φ₀ p₀ ∧ Equation f φ₀ p p₀ t c ∧
    Reconstructed height hv T.target f p

def pathIISet := {t ∈ Icc (0:ℝ) 1 | PathIISolved height hv T t}


theorem path_II_start (hj : Junction height hv T A) :
    PathIISolved height hv T 0 := by
  obtain ⟨f,p,hp,hn,_,he,hR,_⟩ := hj
  exact ⟨f,p,0,hp,hn,he,hR⟩
#print axioms path_II_start
end PolarVolumes.LocalLift

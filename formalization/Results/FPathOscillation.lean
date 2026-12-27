import Results.FMetricReal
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

theorem FixedMetric.oscillation (hm : FixedMetric height hv T) :
    ∃ B : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Icc (0:ℝ) 1 → Primal (body v z) f p → Normalized f φ₀ p₀ →
      First φ₀ p p₀ t c → Reconstructed height hv T.target f p →
      ∀ x y, |(f x - φ₀ x) - (f y - φ₀ y)| ≤ B := by
  obtain ⟨M,_,_,_,_,_,_,hu⟩ := hm
  refine ⟨2*M,?_⟩
  intro t c f p ht hp hn he hr x y
  have h := (hu t c f p ht hp hn he hr).1.2
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h x).1 (h y).1)

#print axioms FixedMetric.oscillation
end PolarVolumes.LocalLift

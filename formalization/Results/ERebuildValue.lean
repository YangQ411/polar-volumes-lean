import Results.ERebuildSplit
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
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

def newGrad (F : Fan ι) (z : Plane) (k G : Plane → Plane) (R : ι → Plane → ℝ)
    (q : Plane) : Plane :=
  k (G q) - changeGrad F z (fun i => R i (G q))

def remainder (v : ι → Vec) (F : Fan ι) (z : Plane) (k G : Plane → Plane)
    (R : ι → Plane → ℝ) (b : ℝ) (u : Plane → ℝ) (q : Plane) :=
  dot (newGrad F z k G R q) q - dot (k (G q)) (G q) + b - u (G q) +
    (regularPart v F z q - regularPart v F z (G q) - ∑ i, Real.log (R i (G q))) / 3

def newPot (v : ι → Vec) (F : Fan ι) (z : Plane) (h : Plane → ℝ) (k G : Plane → Plane)
    (R : ι → Plane → ℝ) (b : ℝ) (u : Plane → ℝ) (q : Plane) :=
  h (G q) + remainder v F z k G R b u q

include hv in
theorem new_value (h : Plane → ℝ) (k G : Plane → Plane)
    (R : ι → Plane → ℝ) (b : ℝ) (u : Plane → ℝ) (q : Plane)
    (hq : q ∈ interior (body v z)) (hy : G q ∈ interior (body v z))
    (hp : ∀ i, 0 < R i (G q)) (he : ∀ i, ℓ v z q i = ℓ v z (G q) i * R i (G q)) :
    Weight.grad v F z (newGrad F z k G R) q = Weight.grad v F z k (G q) ∧
    Weight.potential v z (newPot v F z h k G R b u) q =
      dot (Weight.grad v F z k (G q)) q -
        (dot (Weight.grad v F z k (G q)) (G q) - Weight.potential v z h (G q) - b + u (G q)) := by
  obtain ⟨hs,hl⟩ := split_shift hv hy (fun i => R i (G q)) hp he
  have hg : Weight.grad v F z (newGrad F z k G R) q = Weight.grad v F z k (G q) := by
    rw [Weight.grad,Weight.grad,newGrad,hs]; abel
  refine ⟨hg,?_⟩
  have hq' := split_reference hv z q hq
  have hy' := split_reference hv z (G q) hy
  rw [hl] at hq'
  rw [show dot (Weight.grad v F z k (G q)) q = dot (Reference.g v F z q) q +
      dot (newGrad F z k G R q) q by rw [← hg,Weight.grad]; simp [dot]; ring,
    Weight.grad,Weight.potential,Weight.potential,newPot,remainder]
  rw [show dot (Reference.g v F z (G q) + k (G q)) (G q) =
      dot (Reference.g v F z (G q)) (G q) + dot (k (G q)) (G q) by simp [dot]; ring]
  linarith

#print axioms new_value
end Rebuild
end PolarVolumes.LocalLift

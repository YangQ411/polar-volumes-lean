import Results.ERebuildValue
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

theorem dual_gradient {K : Set Plane} {f : Plane → ℝ} {p : Plane → Plane}
    (P : Primal K f p) (l : Plane → ℝ) (g : Plane → Plane)
    (hi : ∀ q ∈ interior K, p (g q) = q)
    (he : ∀ q ∈ interior K, l q = dot (g q) q - f (g q))
    (hg : ∀ q ∈ interior K, DifferentiableAt ℝ g q)
    (q : Plane) (hq : q ∈ interior K) : HasFDerivAt l (cot (g q)) q := by
  have ht := (hg q hq).hasFDerivAt
  have hu := ((cotL.hasFDerivAt.comp q ht).clm_apply (hasFDerivAt_id q)).sub
    ((P.grad _).comp q ht)
  rw [hi q hq] at hu
  have hh := hu.congr_of_eventuallyEq
    (show l =ᶠ[𝓝 q] (fun y => (cotL ∘ g) y (id y) - (f ∘ g) y) from
      (isOpen_interior.eventually_mem hq).mono fun x hx => he x hx)
  convert hh using 1
  ext d
  simp [cotL,cot,cot_apply,dot]
  <;> ring

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

include hv in
theorem correction_gradient {f : Plane → ℝ} {p : Plane → Plane}
    (P : Primal (body v z) f p) (l : Plane → ℝ) (k : Plane → Plane)
    (hi : ∀ q ∈ interior (body v z), p (Weight.grad v F z k q) = q)
    (he : ∀ q ∈ interior (body v z), Weight.potential v z l q =
      dot (Weight.grad v F z k q) q - f (Weight.grad v F z k q))
    (hk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
    (q : Plane) (hq : q ∈ interior (body v z)) :
    HasFDerivAt l (cot (k q)) q := by
  have hh := dual_gradient P _ _ hi he (fun y hy =>
    (Weight.smooth v F z k hv hk y hy).differentiableAt (by simp)) q hq
  have hs := hh.sub (Reference.grad v F z hv q hq)
  have hx : cot (Weight.grad v F z k q) = cot (Reference.g v F z q) + cot (k q) :=
    map_add cotL _ _
  rw [hx,add_sub_cancel_left] at hs
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    simp [Weight.potential])

#print axioms correction_gradient
end Rebuild
end PolarVolumes.LocalLift

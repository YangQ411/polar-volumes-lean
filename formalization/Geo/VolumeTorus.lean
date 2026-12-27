import Geo.Volume
import QTorus

/-! Links presented by the II-B geometric hypotheses. -/
noncomputable section
namespace Geo.Vol
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Matrix
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [SecondCountableTopology M]
  [Nonempty M] {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}

theorem invariant (h : Input D g ν) (ht : ChartTorus D g ξ η a b) (t : Reduction.T) :
    Measure.map (a t) ν = ν := by
  obtain ⟨_,ha,hz,hr,_,_,hc⟩ := ht
  let e : M ≃ₜ M := {
    toFun := a t
    invFun := a (-t)
    left_inv := fun x => by rw [← ha,neg_add_cancel,hz]
    right_inv := fun x => by rw [← ha,add_neg_cancel,hz]
    continuous_toFun := (a t).continuous
    continuous_invFun := (a (-t)).continuous }
  have hh (j : J) : Compatible D g (e.transOpenPartialHomeomorph (chart D j)) (g j) := by
    intro i x _ hx
    have hy : a (-t) ((D j).symm (modelEquiv.symm x)) ∈ (D i).source := hx
    refine ⟨?_,((hc j i).2 (-t) x hy).1⟩
    obtain ⟨s,hs⟩ := hr (-t)
    rw [← hs] at hy
    change ContDiffAt ℝ ∞ (inChart D a j i (-t)) x
    rw [← hs]
    exact ((hc j i).1 s x hy).comp x
      (show ContDiffAt ℝ ∞ (fun y => (s,y)) x from contDiffAt_const.prodMk contDiffAt_id)
  exact (h.transport h e hh).1

end Geo.Vol
#print axioms Geo.Vol.invariant


import Geo.ForwardTorus
import LinkTopology
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}

structure Link (k : ℕ) (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M) : Prop where
  inhabited : Nonempty M
  compact : CompactSpace M
  connected : ConnectedSpace M
  t2 : T2Space M
  count : SecondCountableTopology M
  manifold : IsManifold 𝓘(ℝ,Coord) ∞ M
  dimension : Module.finrank ℝ Coord = 5
  preferred : ∀ p : M, ∃ i, chartAt Coord p = D i
  metric : ChartMetric D g
  contact : ChartContact D g ξ η
  torus : ChartTorus D g ξ η a b
  volume : Vol.Input D g ν
  simple : SimplyConnectedSpace M
  betti : P2Link.betti M k

variable {k : ℕ}
theorem ofLinkMetric (h : Fwd.LinkMetric D g ξ η a b ν) (hs : SimplyConnectedSpace M)
    (hb : P2Link.betti M k) : Link k D g ξ η a b ν := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,hg,hc,ht,hv,_⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,hg,hc,ht,Vol.ofGram hg hv.1,hs,hb⟩

def expChart : OpenPartialHomeomorph ℝ ℝ where
  toFun := Real.exp
  invFun := Real.log
  source := univ
  target := Ioi 0
  map_source' := fun x _ => Real.exp_pos x
  map_target' := fun _ _ => trivial
  left_inv' := fun x _ => Real.log_exp x
  right_inv' := fun _ h => Real.exp_log h
  open_source := isOpen_univ
  open_target := isOpen_Ioi
  continuousOn_toFun := Real.continuous_exp.continuousOn
  continuousOn_invFun := Real.continuousOn_log.mono (fun x hx => (show (0:ℝ) < x from hx).ne')

def A (D : J → OpenPartialHomeomorph M Coord) (i : J) :
    OpenPartialHomeomorph (ℝ × M) (ℝ × Domain) := expChart.prod (Vol.chart D i)

namespace Link
variable (h : Link k D g ξ η a b ν)

include h in
theorem laws : Vol.Laws D g ν ∧ ∀ t, Measure.map (a t) ν = ν := by
  let _ := h.inhabited
  let _ := h.compact
  let _ := h.count
  exact ⟨Geo.measure h.volume,Vol.invariant h.volume h.torus⟩

@[instance_reducible] def action (h : Link k D g ξ η a b ν) : MulAction P2B.T M where
  smul t p := a (radiansEquiv.symm t) p
  one_smul p := by change a (radiansEquiv.symm 1) p = p; rw [symm_one]; exact h.torus.2.2.1 p
  mul_smul t s p := by change a (radiansEquiv.symm (t*s)) p = _; rw [symm_mul]; exact h.torus.2.1 _ _ p

@[instance_reducible] def coneAction (h : Link k D g ξ η a b ν) : MulAction P2B.T (ℝ × M) where
  smul t p := (p.1,a (radiansEquiv.symm t) p.2)
  one_smul p := by change (p.1,a (radiansEquiv.symm 1) p.2) = p; rw [symm_one,h.torus.2.2.1]
  mul_smul t s p := by change (p.1,a (radiansEquiv.symm (t*s)) p.2) = _; rw [symm_mul,h.torus.2.1]; rfl

theorem action_smul (t : P2B.T) (p : M) :
    let _ := h.action
    t • p = a (radiansEquiv.symm t) p := by rfl

theorem cone_smul (t : P2B.T) (p : ℝ × M) :
    let _ := h.coneAction
    t • p = (p.1,a (radiansEquiv.symm t) p.2) := by rfl

theorem faithful :
    let _ := h.action
    FaithfulSMul P2B.T M := by
  let _ := h.action
  exact ⟨fun {_ _} eq => radiansEquiv.symm.injective (h.torus.1 (ContinuousMap.ext eq))⟩

theorem coneFaithful :
    let _ := h.coneAction
    FaithfulSMul P2B.T (ℝ × M) := by
  let _ := h.coneAction
  refine ⟨fun {_ _} eq => radiansEquiv.symm.injective (h.torus.1 (ContinuousMap.ext ?_))⟩
  exact fun x => congrArg Prod.snd (eq (0,x))

theorem continuous :
    let _ := h.action
    ContinuousSMul P2B.T M := by
  let _ := h.compact
  let _ := h.t2
  let _ := h.action
  exact ⟨(a.continuous.comp (radiansEquiv.symm.continuous.comp continuous_fst)).eval continuous_snd⟩

theorem coneContinuous :
    let _ := h.coneAction
    ContinuousSMul P2B.T (ℝ × M) := by
  let _ := h.compact
  let _ := h.t2
  let _ := h.coneAction
  exact ⟨continuous_snd.fst.prodMk
    ((a.continuous.comp (radiansEquiv.symm.continuous.comp continuous_fst)).eval continuous_snd.snd)⟩

end Link
end Geo.Forward
#print axioms Geo.Forward.ofLinkMetric
#print axioms Geo.Forward.Link.coneFaithful
#print axioms Geo.Forward.Link.coneContinuous


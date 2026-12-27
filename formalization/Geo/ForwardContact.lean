import Geo.ForwardDomain
import Geo.ForwardBall
import Geo.Transport
import Geo.ForwardLink
import Geo.ForwardAction
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}

variable {k : ℕ}

open Geo.Transport

omit [MeasurableSpace M] [ChartedSpace Coord M] in
theorem coversTarget (hm : ChartMetric D g) (i : J) (x : Domain) :
    x ∈ (Vol.chart D i).target := ⟨trivial,hm.2.1 i _⟩

omit [MeasurableSpace M] [ChartedSpace Coord M] in
theorem contactDerived (hm : ChartMetric D g) (d : RealData D g ξ a)
    (hz : ∀ p, a 0 p = p)
    (he : ∀ i x u, η i x ![u] = g i x (ξ i x) u) : ChartContact D g ξ η := by
  have hs := coversTarget hm
  have hx : ξ = fun i => xi (d.J i) := funext fun i => funext fun x => (d.xi i x (hs i x)).symm
  have hy : η = fun i => form (g i) (d.J i) := by
    funext i x
    ext v
    have hv : v = ![v 0] := funext fun j => by fin_cases j; rfl
    rw [hv,he,← d.xi i x (hs i x)]
    rfl
  rw [hx,hy]
  constructor
  · intro i
    have t := d.cone i
    have j := d.parallel i
    have sx : ContDiff ℝ ∞ (xi (d.J i)) := contDiff_iff_contDiffAt.mpr
      fun x => smoothXi j (hs i x)
    have sg : ContDiff ℝ ∞ (g i) := contDiff_iff_contDiffAt.mpr
      fun x => t.smooth x (hs i x)
    refine ⟨sx,fun u => (sg.clm_apply sx).clm_apply contDiff_const,
      fun _ _ => rfl,fun x => unit j (hs i x),?_,?_⟩
    · intro x u
      simp only [formD t j (hs i x)]
      exact reeb t j (hs i x) u
    · intro x u hu he'
      obtain ⟨w,hw,hw'⟩ := contact t j (hs i x) u hu he'
      exact ⟨w,hw,(formD t j (hs i x) u w).symm ▸ hw'⟩
  intro i j x hu
  have hy' : a 0 ((Vol.chart D i).symm x) ∈ (D j).source := by
    rw [hz]
    exact hu.2
  have pres := d.action i j 0 x (hs i x) hy'
  have e : inChart D a i j 0 = change D i j := by
    funext y
    rw [inChart,hz]
    rfl
  rw [e] at pres
  exact (restrictMap ((hm.2.2.2.2.2 i j x hu).1.differentiableAt (by simp))
    (pres 1 one_pos)).2

def RadianAction (D : J → OpenPartialHomeomorph M Coord)
    (ξ : J → Domain → Domain) (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) : Prop :=
  Function.Injective a ∧
  (∀ t s p, a (t+s) p = a t (a s p)) ∧ (∀ p, a 0 p = p) ∧
  (∀ i (p : M) (s : ℝ), a (radians (s • b)) p ∈ (D i).source →
    let γ := fun t : ℝ => modelEquiv (D i (a (radians (t • b)) p))
    HasDerivAt γ (ξ i (γ s)) s) ∧
  ∀ i j s x, a (radians s) ((D i).symm (modelEquiv.symm x)) ∈ (D j).source →
    ContDiffAt ℝ ∞ (fun p : ConeHessian.Space × Domain => inChart D a i j (radians p.1) p.2) (s,x)

omit [MeasurableSpace M] [ChartedSpace Coord M] in
theorem actionDerived (hm : ChartMetric D g) (d : RealData D g ξ a)
    (ha : RadianAction D ξ a b)
    (he : ∀ i x u, η i x ![u] = g i x (ξ i x) u) : ChartTorus D g ξ η a b := by
  obtain ⟨hin,hmul,hz,hb,hs⟩ := ha
  refine ⟨hin,hmul,hz,radians_surjective,?_,hb,fun i j => ⟨hs i j,?_⟩⟩
  · intro s
    rw [← radians_period]
    constructor
    · intro h
      apply hin
      exact ContinuousMap.ext fun p => (h p).trans (hz p).symm
    · intro h
      rw [h]
      exact hz
  · intro t x hy
    let F := inChart D a i j t
    have hct : ContDiffAt ℝ ∞ F x := by
      obtain ⟨s,hs'⟩ := radians_surjective t
      unfold F
      rw [← hs'] at hy ⊢
      exact (hs i j s x hy).comp x
        (show ContDiffAt ℝ ∞ (fun y => (s,y)) x from contDiffAt_const.prodMk contDiffAt_id)
    have h := restrictMap (hct.differentiableAt (by simp))
      (d.action i j t x (coversTarget hm i _) hy 1 one_pos)
    refine ⟨h.1,?_,?_⟩
    · simpa only [d.xi i x (coversTarget hm i _),d.xi j (F x) (coversTarget hm j _)] using h.2.1
    · intro u
      rw [he,he,← d.xi i x (coversTarget hm i _),← d.xi j _ (coversTarget hm j _)]
      exact h.2.2 u

/-- The common presentation can equivalently start directly from the Einstein
link, the radian action, its generator, and the parallel cone structure. -/
structure Ordinary (k : ℕ) (D : J → OpenPartialHomeomorph M Coord)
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
  dual : ∀ i x u, η i x ![u] = g i x (ξ i x) u
  action : RadianAction D ξ a b
  volume : Vol.Input D g ν
  simple : SimplyConnectedSpace M
  betti : P2Link.betti M k
  tensors : ∃ d : RealData D g ξ a,
    ∀ i x, x ∈ (Vol.chart D i).target → Fwd.Warp.Einstein (g i) (d.conn i) x

theorem ordinary_iff : Ordinary k D g ξ η a b ν ↔ Eligible k D g ξ η a b ν := by
  rw [eligible_iff]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h.tensors
    exact ⟨⟨h.inhabited,h.compact,h.connected,h.t2,h.count,h.manifold,h.dimension,
      h.preferred,h.metric,contactDerived h.metric d h.action.2.2.1 h.dual,
      actionDerived h.metric d h.action h.dual,h.volume,h.simple,h.betti⟩,d,hd⟩
  · rintro ⟨h,hd⟩
    obtain ⟨hi,hm,hz,_,_,hb,ht⟩ := h.torus
    exact ⟨h.inhabited,h.compact,h.connected,h.t2,h.count,h.manifold,h.dimension,
      h.preferred,h.metric,fun i => (h.contact.1 i).2.2.1,
      ⟨hi,hm,hz,hb,fun i j => (ht i j).1⟩,h.volume,h.simple,h.betti,hd⟩

end Geo.Forward
#print axioms Geo.Forward.contactDerived
#print axioms Geo.Forward.actionDerived
#print axioms Geo.Forward.ordinary_iff


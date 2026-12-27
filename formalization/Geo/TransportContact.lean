import Geo.TransportRealize
noncomputable section
namespace Geo.Forward.Link
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Geo.Transport
open MeasureTheory Set TopologicalSpace Filter IsManifold
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (ℝ × Domain) ≃L[ℝ] V)


open Geo.Transport.Reference Geo.Transport.Window P2B P3A P3
variable (d : RealData D g ξ a)




theorem contactMoment (p : ℝ × M) (i : J) (hp : p.2 ∈ (D i).source) (u : E 3) :
    let γ := fun t : ℝ => modelEquiv (D i (a (radians (t • u)) p.2))
    DifferentiableAt ℝ γ 0 ∧
    h.μ d p u = (Real.exp p.1)^2 / 2 * η i (modelEquiv (D i p.2)) ![deriv γ 0] := by
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ (ℝ × Domain)
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  let e := q.w i
  have hi : p ∈ e.c.source := ⟨trivial,by simpa using hp⟩
  let γ := fun t : ℝ => modelEquiv (D i (a (radians (t • u)) p.2))
  have eq : γ = fun t => (e.c (P2B.orbit u t • p)).2 := by
    funext t
    change _ = modelEquiv (D i (a (radiansEquiv.symm (P2B.orbit u t)) p.2))
    rw [symm_orbit]
  let w := e.speed (e.c p) u
  have dh : HasDerivAt γ w.2 0 := by
    rw [eq]
    exact (ContinuousLinearMap.snd ℝ ℝ Domain).hasFDerivAt.comp_hasDerivAt _
      (e.velocity hi q.joint u)
  refine ⟨dh.differentiableAt,?_⟩
  change q.moment p u = (Real.exp p.1)^2 / 2 * η i (e.c p).2 ![deriv γ 0]
  have hr : e.c p ∈ Fwd.Warp.region (Vol.chart D i).target :=
    ⟨Real.exp_pos p.1,(Vol.chart D i).map_source hi.2⟩
  have hξ : d.J i (e.c p) (radialMap (e.c p)) = Fwd.Warp.hor (ξ i (e.c p).2) := by
    rw [radialReeb (d.cone i) (d.parallel i) hr,d.xi _ _ hr.2]
  have t := q.change e hi i hi
  rw [q.evaluate e hi,← t.form,t.radial,e.sendD (q.w i) hi hi q.joint,dh.deriv,
      (h.contact.1 i).2.2.1]
  change (1/2:ℝ) * Fwd.Warp.G (g i) (e.c p)
      (d.J i (e.c p) (radialMap (e.c p))) w = _
  rw [hξ,Fwd.Warp.G]
  simp only [Fwd.Warp.hor,zero_mul,zero_add,show (e.c p).1 = Real.exp p.1 from rfl]
  ring

end Geo.Forward.Link
#print axioms Geo.Forward.Link.contactMoment

import Extremal.TraceKilling
import Extremal.TraceGlue
import Geo.ForwardDomain
import Geo.TransportAlign
noncomputable section
namespace Extremal
open Geo Geo.Transport Geo.Forward P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter P3A
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


def negJ (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) (i : J) (u : E 3) : R → R :=
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ R
  let _ := h.charts L
  negField (h.canonical d L) i u

variable {i j : J} {p z : R}

theorem negJ_smooth (hp : p ∈ region (Vol.chart D i).target) (u : E 3) :
    ContDiffAt ℝ ∞ (negJ h d i u) p := by
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ R
  let _ := h.charts L
  exact negField_smooth (h.canonical d L) (i:=i) (x:=p) hp u

theorem div_zero (hp : p ∈ region (Vol.chart D i).target)
    (hf : RicciFlat (d.conn i) p) (u : E 3) :
    fderiv ℝ (div (d.conn i) (negJ h d i u)) p = 0 := by
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ R
  let _ := h.charts L
  let q := h.canonical d L
  let X := fun z => (q.w i).speed z u
  have dx : ContDiffAt ℝ ∞ X p :=
    ((q.w i).smoothSpeed q.joint (x:=p) hp).clm_apply contDiffAt_const
  have H (x : R) (hx : x ∈ region (Vol.chart D i).target) :
      nab (d.conn i) (negJ h d i u) x = -((nab (d.conn i) X x).comp (d.J i x)) ∧
      div (d.conn i) X x = 0 :=
    both_generator q (i:=i) (x:=x) hx (C:=d.conn i) ((d.cone i).torsion x hx)
      ((d.parallel i).parallel x hx) ((d.cone i).compatible x hx) u
  have ev : ∀ᶠ x in 𝓝 p, x ∈ region (Vol.chart D i).target := (A D i).open_target.mem_nhds hp
  exact flat_divergence ((d.cone i).regular p hp) ((d.parallel i).smooth p hp) dx
    (negJ_smooth h d hp u) (ev.mono fun x hx => (d.cone i).torsion x hx)
    ((d.parallel i).parallel p hp) (ev.mono fun x hx => (H x hx).1)
    (ev.mono fun x hx => (H x hx).2) hf

theorem div_local (hf : ∀ i p, p ∈ region (Vol.chart D i).target → RicciFlat (d.conn i) p)
    (hp : p ∈ region (Vol.chart D i).target) (hz : z ∈ region (Vol.chart D i).target) (u : E 3) :
    div (d.conn i) (negJ h d i u) p = div (d.conn i) (negJ h d i u) z := by
  have op : IsOpen (region (Vol.chart D i).target) := (A D i).open_target
  have pc : IsPreconnected (region (Vol.chart D i).target) := by
    have he : region (Vol.chart D i).target = Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set Domain) :=
      Set.ext fun x => ⟨fun h' => ⟨h'.1,trivial⟩,fun h' => ⟨h'.1,toTarget h _ _⟩⟩
    rw [he]
    exact (isPreconnected_Ioi (α:=ℝ)).prod isPreconnected_univ
  refine op.is_const_of_fderiv_eq_zero (𝕜:=ℝ) pc ?_ (fun x hx => div_zero h d hx (hf i x hx) u) hp hz
  intro x hx
  exact ((div_smooth ((d.cone i).regular x hx) (negJ_smooth h d hx u)).differentiableAt
    (by simp)).differentiableWithinAt

theorem div_reeb (hp : p ∈ region (Vol.chart D i).target) :
    div (d.conn i) (negJ h d i b) p = 6 := by
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ R
  let _ := h.charts L
  let q := h.canonical d L
  have ev : negJ h d i b =ᶠ[𝓝 p] radialMap := by
    filter_upwards [(A D i).open_target.mem_nhds hp] with x hx
    have e := q.reeb i _ ((q.w i).c.map_target hx)
    rw [(q.w i).c.right_inv hx] at e
    change -((q.P i).J x ((q.w i).speed x b)) = _
    rw [e]
    change -(d.J i x (d.J i x (radialMap x))) = _
    rw [(d.parallel i).sq x hx,neg_neg]
  have hE : (nab (d.conn i) (negJ h d i b) p).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    change fderiv ℝ (negJ h d i b) p v + d.conn i p (negJ h d i b p) v = v
    rw [ev.fderiv_eq,ev.self_of_nhds,(d.cone i).torsion p hp]
    exact radialDerivative (d.cone i) hp v
  change LinearMap.trace ℝ R _ = _
  rw [hE,LinearMap.trace_id,Module.finrank_prod,Fwd.Warp.dimension]
  norm_num

end Extremal

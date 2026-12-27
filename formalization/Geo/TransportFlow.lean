import Geo.TransportWindow
noncomputable section
namespace Geo.Transport
open Set Filter P2B P3A P3
open scoped ContDiff Topology Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 350000

namespace Window
variable {Z X U V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace X] [ChartedSpace Z X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : Window Z X V) (d : Window Z X U) (k : Window Z X W)
  {p : X} (hp : p ∈ e.c.source) (hd : p ∈ d.c.source)


variable [MulAction T X] (hs : Forward.Joint X Z) {t : T} (ht : t • p ∈ d.c.source)
  {x : V} (hx : x ∈ e.c.target)

theorem orbitNear (p : X) (u : E 3) (hs : Forward.Joint X Z) :
    Tendsto (fun t => P2B.orbit u t • p) (𝓝 0) (𝓝 p) := by
  have a : Continuous (fun t : ℝ => (t • u,p)) := by fun_prop
  have b := (hs.continuous.comp a).continuousAt (x := 0)
  rw [ContinuousAt,Function.comp_apply,zero_smul] at b
  simp only [expV_zero,one_smul] at b
  exact b

include hp hs ht in
theorem send (u : E 3) :
    e.push d t p (e.speed (e.c p) u) = d.speed (d.c (t • p)) u := by
  have dv := e.velocity hp hs u
  have eq : P2B.orbit u 0 = 1 := by
    change expV ((0:ℝ) • u) = 1
    rw [zero_smul,expV_zero]
  have dr := e.runDiff d hp hs ht
  have d0 : e.c (P2B.orbit u 0 • p) = e.c p := by rw [eq,one_smul]
  rw [← d0] at dr
  have ev : (fun s => d.c (P2B.orbit u s • t • p)) =ᶠ[𝓝 0]
      e.run d t ∘ fun s => e.c (P2B.orbit u s • p) := by
    filter_upwards [orbitNear p u hs (e.c.open_source.mem_nhds hp)] with s h
    simp only [Function.comp_apply,run,e.c.left_inv h,← mul_smul,mul_comm t]
  exact ((dr.comp_hasDerivAt 0 dv).congr_of_eventuallyEq ev).unique (d.velocity ht hs u)

include hp hd hs in
theorem sendD (u : E 3) :
    e.D d p (e.speed (e.c p) u) = d.speed (d.c p) u := by
  have ht : (1:T) • p ∈ d.c.source := by rwa [one_smul]
  have hr : e.run d 1 = d.c ∘ e.c.symm := by funext x; simp [run]
  simpa [D,push,hr] using e.send d hp hs ht u

def along (x : V) (u : E 3) (s : ℝ) := fderiv ℝ (e.run e (P2B.orbit u s)) x

include hx in
theorem unit (u : E 3) (v : V) : e.along x u 0 v = v := by
  have ev : e.run e (P2B.orbit u 0) =ᶠ[𝓝 x] id := by
    filter_upwards [e.c.open_target.mem_nhds hx] with y hy
    change e.c (expV ((0:ℝ) • u) • e.c.symm y) = y
    rw [zero_smul,expV_zero,one_smul,e.c.right_inv hy]
  rw [along,ev.fderiv_eq,fderiv_id]
  rfl

include hx hs in
theorem mixed (u : E 3) (v : V) :
    HasDerivAt (fun t => e.along x u t v) (fderiv ℝ (fun y => e.speed y u) x v) 0 := by
  let D := fderiv ℝ e.flow
  let B := fderiv ℝ D (0,x)
  have hf := e.flowSmooth hs hx
  have da : ContDiffAt ℝ ∞ D (0,x) := hf.fderiv_right (by simp)
  have dd : HasFDerivAt D B (0,x) := (da.differentiableAt (by simp)).hasFDerivAt
  have dc (w : E 3 × V) := hasFDerivAt_const (𝕜:=ℝ) w ((0:E 3),x)
  have dI : HasFDerivAt (fun y : V => ((0 : E 3),y)) (ContinuousLinearMap.inr ℝ (E 3) V) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have dX : fderiv ℝ (fun y => e.speed y u) x v = B (0,v) (u,0) := by
    have t := (dd.clm_apply (dc (u,0))).comp x dI
    change fderiv ℝ ((fun z => D z (u,0)) ∘ fun y : V => ((0 : E 3),y)) x v = _
    rw [t.fderiv]
    simp
  have dT : HasDerivAt (fun t : ℝ => (t • u,x)) (u,0) 0 :=
    (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u :
      HasDerivAt (fun t : ℝ => t • u) u 0).prodMk (hasDerivAt_const _ _)
  have ev : (fun t => e.along x u t v) =ᶠ[𝓝 0] fun t : ℝ => D (t • u,x) (0,v) := by
    have ht : Tendsto (fun t : ℝ => (t • u,x)) (𝓝 0) (𝓝 (0,x)) := by
      simpa [ContinuousAt] using dT.continuousAt
    filter_upwards [ht.eventually ((hf.of_le (m:=1) (by simp)).eventually (by simp))] with t h
    have dq : HasFDerivAt (fun y : V => (t • u,y)) (ContinuousLinearMap.inr ℝ (E 3) V) x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact congrArg (fun A : V →L[ℝ] V => A v)
      ((h.differentiableAt (by simp)).hasFDerivAt.comp x dq).fderiv
  have dj := dd.clm_apply (dc (0,v))
  rw [← show ((0:ℝ) • u,x) = ((0:E 3),x) by rw [zero_smul]] at dj
  have hr := dj.comp_hasDerivAt 0 dT
  have r : B (0,v) (u,0) = B (u,0) (0,v) := hf.isSymmSndFDerivAt (by simp) _ _
  rw [dX,r]
  apply HasDerivAt.congr_of_eventuallyEq _ ev
  simp at hr
  exact hr

end Window
end Geo.Transport
#print axioms Geo.Transport.Window.send
#print axioms Geo.Transport.Window.mixed

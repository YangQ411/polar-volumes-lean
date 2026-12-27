import Geo.TransportPull
import Geo.ForwardAtlas
import Geo.ForwardActionTwo
import Geo.Unit

noncomputable section
namespace Geo.Transport
open Set Filter P2B P3A P3
open scoped ContDiff Topology Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 350000

structure Window (Z X V : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace X] [ChartedSpace Z X] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  c : OpenPartialHomeomorph X V
  fw : ContMDiffOn 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ c c.source
  bw : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,Z) ∞ c.symm c.target

namespace Window
variable {Z X U V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace X] [ChartedSpace Z X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : Window Z X V) (d : Window Z X U) (k : Window Z X W)
  {p : X} (hp : p ∈ e.c.source) (hd : p ∈ d.c.source)

def std (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z X]
    [IsManifold 𝓘(ℝ,Z) ∞ X] (p : X) : Window Z X Z :=
  ⟨chartAt Z p,contMDiffOn_chart,contMDiffOn_chart_symm⟩

theorem forward (hp : p ∈ e.c.source) : ContMDiffAt 𝓘(ℝ,Z) 𝓘(ℝ,V) ∞ e.c p :=
  e.fw.contMDiffAt (e.c.open_source.mem_nhds hp)
theorem backward {x : V} (hx : x ∈ e.c.target) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,Z) ∞ e.c.symm x :=
  e.bw.contMDiffAt (e.c.open_target.mem_nhds hx)

def D (p : X) := fderiv ℝ (d.c ∘ e.c.symm) (e.c p)

include hp hd in
theorem smooth : ContDiffAt ℝ ∞ (d.c ∘ e.c.symm) (e.c p) := by
  have a : e.c.symm (e.c p) ∈ d.c.source := by rwa [e.c.left_inv hp]
  exact ((d.forward a).comp _ (e.backward (e.c.map_source hp))).contDiffAt

include hp hd in
theorem diff : HasFDerivAt (d.c ∘ e.c.symm) (e.D d p) (e.c p) :=
  ((e.smooth d hp hd).differentiableAt (by simp)).hasFDerivAt

include hp hd in
theorem left : Function.LeftInverse (d.D e p) (e.D d p) := by
  have a := d.diff e hd hp
  have b : (d.c ∘ e.c.symm) (e.c p) = d.c p := by simp [e.c.left_inv hp]
  rw [← b] at a
  have c := a.comp _ (e.diff d hp hd)
  have ev : id =ᶠ[𝓝 (e.c p)] (e.c ∘ d.c.symm) ∘ d.c ∘ e.c.symm := by
    have q : e.c.symm (e.c p) ∈ d.c.source := by rwa [e.c.left_inv hp]
    filter_upwards [e.c.open_target.mem_nhds (e.c.map_source hp),
      (e.backward (e.c.map_source hp)).continuousAt (d.c.open_source.mem_nhds q)] with y hy h
    simp only [Function.comp_apply,id_eq,d.c.left_inv h,e.c.right_inv hy]
  have r := (c.congr_of_eventuallyEq ev).unique (hasFDerivAt_id _)
  exact fun v => congrArg (fun A : V →L[ℝ] V => A v) r

include hp hd in
theorem tower (hk : p ∈ k.c.source) :
    (d.D k p).comp (e.D d p) = e.D k p := by
  have a := d.diff k hd hk
  have b : (d.c ∘ e.c.symm) (e.c p) = d.c p := by simp [e.c.left_inv hp]
  rw [← b] at a
  have c := a.comp _ (e.diff d hp hd)
  have ev : k.c ∘ e.c.symm =ᶠ[𝓝 (e.c p)] (k.c ∘ d.c.symm) ∘ d.c ∘ e.c.symm := by
    have q : e.c.symm (e.c p) ∈ d.c.source := by rwa [e.c.left_inv hp]
    filter_upwards [(e.backward (e.c.map_source hp)).continuousAt (d.c.open_source.mem_nhds q)] with y h
    simp only [Function.comp_apply,d.c.left_inv h]
  exact (c.congr_of_eventuallyEq ev).unique (e.diff k hp hk)

variable [MulAction T X] (hs : Forward.Joint X Z) {t : T} (ht : t • p ∈ d.c.source)

def run (t : T) (x : V) := d.c (t • e.c.symm x)
def push (t : T) (p : X) := fderiv ℝ (e.run d t) (e.c p)
def flow (z : E 3 × V) := e.run e (expV z.1) z.2
def speed (x : V) := (fderiv ℝ e.flow (0,x)).comp (ContinuousLinearMap.inl ℝ (E 3) V)

include hp hs ht in
theorem runDiff : HasFDerivAt (e.run d t) (e.push d t p) (e.c p) := by
  have a : t • e.c.symm (e.c p) ∈ d.c.source := by rwa [e.c.left_inv hp]
  have hi := ((Forward.translate hs t) _).comp (e.c p) (e.backward (e.c.map_source hp))
  have h := (d.forward a).comp (e.c p) hi
  exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

include hp hs ht in
theorem pushAfter (hk : t • p ∈ k.c.source) :
    (d.D k (t • p)).comp (e.push d t p) = e.push k t p := by
  have a := d.diff k ht hk
  have b : e.run d t (e.c p) = d.c (t • p) := by simp [run,e.c.left_inv hp]
  rw [← b] at a
  have c := a.comp _ (e.runDiff d hp hs ht)
  have q : t • e.c.symm (e.c p) ∈ d.c.source := by rwa [e.c.left_inv hp]
  have ev : e.run k t =ᶠ[𝓝 (e.c p)] (k.c ∘ d.c.symm) ∘ e.run d t := by
    filter_upwards [(((Forward.translate hs t) _).continuousAt.comp
      (e.backward (e.c.map_source hp)).continuousAt) (d.c.open_source.mem_nhds q)] with y h
    change t • e.c.symm y ∈ d.c.source at h
    simp only [Function.comp_apply,run,d.c.left_inv h]
  exact (c.congr_of_eventuallyEq ev).unique (e.runDiff k hp hs hk)

include hp hd hs in
theorem pushBefore (hk : t • p ∈ k.c.source) :
    (d.push k t p).comp (e.D d p) = e.push k t p := by
  have a := d.runDiff k hd hs hk
  have b : (d.c ∘ e.c.symm) (e.c p) = d.c p := by simp [e.c.left_inv hp]
  rw [← b] at a
  have c := a.comp _ (e.diff d hp hd)
  have ev : e.run k t =ᶠ[𝓝 (e.c p)] d.run k t ∘ d.c ∘ e.c.symm := by
    have q : e.c.symm (e.c p) ∈ d.c.source := by rwa [e.c.left_inv hp]
    filter_upwards [(e.backward (e.c.map_source hp)).continuousAt (d.c.open_source.mem_nhds q)] with y h
    simp only [Function.comp_apply,run,d.c.left_inv h]
  exact (c.congr_of_eventuallyEq ev).unique (e.runDiff k hp hs hk)

include hs in
theorem flowSmooth {x : V} (hx : x ∈ e.c.target) :
    ContDiffAt ℝ ∞ e.flow (0,x) := by
  let z : E 3 × V := (0,x)
  have hi := (e.backward hx).comp z
    ((contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd z).contMDiffAt)
  unfold Forward.Joint at hs
  have hj := (hs _).comp z (contDiffAt_fst.contMDiffAt.prodMk hi)
  have hm : expV z.1 • e.c.symm z.2 ∈ e.c.source := by
    change expV (0 : E 3) • e.c.symm x ∈ e.c.source
    rw [expV_zero,one_smul]
    exact e.c.map_target hx
  exact ((e.forward hm).comp z hj).contDiffAt

include hs in
theorem smoothSpeed {x : V} (hx : x ∈ e.c.target) :
    ContDiffAt ℝ ∞ e.speed x := by
  have d : ContDiffAt ℝ ∞ (fun z : V => ((0 : E 3),z)) x := by fun_prop
  exact (((e.flowSmooth hs hx).fderiv_right (m:=∞) (by simp)).comp x d).clm_comp contDiffAt_const

include hp hs in
theorem velocity (u : E 3) :
    HasDerivAt (fun t => e.c (P2B.orbit u t • p)) (e.speed (e.c p) u) 0 := by
  have b : HasDerivAt (fun t : ℝ => (t • u,e.c p)) (u,0) 0 :=
    (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u :
      HasDerivAt (fun t : ℝ => t • u) u 0).prodMk (hasDerivAt_const _ _)
  have a : DifferentiableAt ℝ e.flow ((0:ℝ) • u,e.c p) := by
    rw [zero_smul]
    exact (e.flowSmooth hs (e.c.map_source hp)).differentiableAt (by simp)
  have q := a.hasFDerivAt.comp_hasDerivAt _ b
  simp only [Function.comp_def,flow,run,e.c.left_inv hp,zero_smul] at q
  exact q

end Window
end Geo.Transport
#print axioms Geo.Transport.Window.pushAfter
#print axioms Geo.Transport.Window.velocity

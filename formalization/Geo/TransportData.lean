import Geo.TransportReference
import Geo.TransportFlow
noncomputable section
namespace Geo.Transport
open Set Filter P2B P3A P3
open scoped ContDiff Topology Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 350000


namespace Reference
variable {Z X K U V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace X] [ChartedSpace Z X] [MulAction T X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {b : E 3} {r : X → ℝ}
  (q : Reference Z X K U b r) (e : Window Z X V) (d : Window Z X W)
  {p : X} (hp : p ∈ e.c.source)


include hp in
theorem xReeb :
    e.speed (e.c p) b = (q.fields e).J (e.c p) ((q.fields e).R (e.c p)) := by
  let i := q.idx p
  have hi : p ∈ (q.w i).c.source := q.mem p
  have hr := q.change e hp i hi
  apply (e.left (q.w i) hp hi).injective
  rw [e.sendD (q.w i) hp hi q.joint,← hr.complex,hr.radial,q.reeb i p hi]

def data (p : X) (hp : p ∈ e.c.source) : ConeData V where
  x := e.c p
  r := r p
  pos := (q.localLaws e hp).pos
  R := (q.fields e).R
  G := (q.fields e).G (e.c p)
  J := (q.fields e).J (e.c p)
  complex := (q.localLaws e hp).sq
  iso := (q.localLaws e hp).iso
  sym := (q.localLaws e hp).sym
  positive := (q.localLaws e hp).positive
  normR := (q.localLaws e hp).norm
  Ω := (q.fields e).form
  compat := fun _ _ => rfl
  Γ := (q.localLaws e hp).connection.choose
  torsion := (q.localLaws e hp).connection.choose_spec.1
  dΩ := fderiv ℝ (q.fields e).form (e.c p)
  dR := fderiv ℝ (q.fields e).R (e.c p)
  form_smooth := ((q.localLaws e hp).smooth.differentiableAt (by simp)).hasFDerivAt
  radial_smooth := ((q.localLaws e hp).smoothR.differentiableAt (by simp)).hasFDerivAt
  parallel := (q.localLaws e hp).connection.choose_spec.2.1
  radial := (q.localLaws e hp).connection.choose_spec.2.2
  X u x := e.speed x u
  b := b
  reeb := q.xReeb e hp
  dX u := fderiv ℝ (fun x => e.speed x u) (e.c p)
  smooth u := (((e.smoothSpeed q.joint (e.c.map_source hp)).clm_apply
    (contDiffAt_const (c:=u))).differentiableAt (by simp)).hasFDerivAt
  γ u t := e.c (P2B.orbit u t • p)
  U u t := e.along (e.c p) u t
  start u := by
    change e.c (expV ((0:ℝ) • u) • p) = _
    rw [zero_smul,expV_zero,one_smul]
  unit u := e.unit (e.c.map_source hp) u
  orbit u := e.velocity hp q.joint u
  mixed u := e.mixed q.joint (e.c.map_source hp) u
  form_action u v := by
    filter_upwards [Window.orbitNear p u q.joint (e.c.open_source.mem_nhds hp)] with t ht
    have ha := q.acts e e hp (t:=P2B.orbit u t) ht
    rw [← ha.radial]
    exact ha.form _ _
  abelian u w := by
    filter_upwards [Window.orbitNear p u q.joint (e.c.open_source.mem_nhds hp)] with t ht
    exact e.send e hp q.joint ht w

def moment (p : X) : P6.Dual :=
  let i := q.idx p
  let y := (q.w i).c p
  (1/2 : ℝ) • (((q.P i).form y ((q.P i).R y)).comp ((q.w i).speed y))

include hp in
theorem evaluate (u : E 3) :
    q.moment p u = (1/2:ℝ) * (q.fields e).form (e.c p) ((q.fields e).R (e.c p)) (e.speed (e.c p) u) := by
  let i := q.idx p
  have hi : p ∈ (q.w i).c.source := q.mem p
  have h := q.change e hp i hi
  rw [← h.form,h.radial,e.sendD (q.w i) hp hi q.joint]
  rfl

theorem evalCoord {x : V} (hx : x ∈ e.c.target) (u : E 3) :
    q.moment (e.c.symm x) u = (1/2:ℝ) * (q.fields e).form x ((q.fields e).R x) (e.speed x u) := by
  rw [q.evaluate e (e.c.map_target hx),e.c.right_inv hx]

include hp in
theorem germ (u : E 3) :
    (q.data e p hp).mu u =ᶠ[𝓝 (e.c p)] fun y => q.moment (e.c.symm y) u := by
  filter_upwards [e.c.open_target.mem_nhds (e.c.map_source hp)] with x hx
  exact (q.evalCoord e hx u).symm

theorem smoothM {x : V} (hx : x ∈ e.c.target) :
    ContDiffAt ℝ ∞ (q.moment ∘ e.c.symm) x := by
  have a := q.localLaws e (e.c.map_target hx)
  rw [e.c.right_inv hx] at a
  have d := ((a.smooth.clm_apply a.smoothR).clm_comp (e.smoothSpeed q.joint hx)).const_smul (1/2:ℝ)
  apply d.congr_of_eventuallyEq
  filter_upwards [e.c.open_target.mem_nhds hx] with x hx
  exact ContinuousLinearMap.ext (q.evalCoord e hx)

end Reference
end Geo.Transport
#print axioms Geo.Transport.Reference.data
#print axioms Geo.Transport.Reference.smoothM

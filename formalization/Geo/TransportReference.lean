import Geo.TransportWindow
noncomputable section
namespace Geo.Transport
open Set Filter P2B P3A P3
open scoped ContDiff Topology Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 350000


structure Reference (Z X K U : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace X] [ChartedSpace Z X] [MulAction T X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (b : E 3) (r : X → ℝ) where
  joint : Forward.Joint X Z
  w : K → Window Z X U
  idx : X → K
  mem : ∀ p, p ∈ (w (idx p)).c.source
  P : K → Tensors U
  laws : ∀ i p, p ∈ (w i).c.source → Laws (P i) ((w i).c p) (r p)
  preserve : ∀ i j t p, p ∈ (w i).c.source → t • p ∈ (w j).c.source →
    Related (P i) ((w i).c p) (P j) ((w j).c (t • p)) ((w i).push (w j) t p)
  reeb : ∀ i p, p ∈ (w i).c.source →
    (w i).speed ((w i).c p) b = (P i).J ((w i).c p) ((P i).R ((w i).c p))

namespace Reference
variable {Z X K U V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace X] [ChartedSpace Z X] [MulAction T X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {b : E 3} {r : X → ℝ}
  (q : Reference Z X K U b r) (e : Window Z X V) (d : Window Z X W)
  {p : X} (hp : p ∈ e.c.source)

def Tfield (x : V) :=
  let p := e.c.symm x
  q.P (q.idx p)

def chart (x : V) := q.w (q.idx (e.c.symm x))
def up (x : V) := e.D (q.chart e x) (e.c.symm x)
def down (x : V) := (q.chart e x).D e (e.c.symm x)
def pt (x : V) := (q.chart e x).c (e.c.symm x)

def fields : Tensors V where
  G x := ((ContinuousLinearMap.compL ℝ V U ℝ).flip (q.up e x)).comp
    (((q.Tfield e x).G (q.pt e x)).comp (q.up e x))
  J x := (q.down e x).comp (((q.Tfield e x).J (q.pt e x)).comp (q.up e x))
  R x := q.down e x ((q.Tfield e x).R (q.pt e x))

include hp in
theorem selected :
    let i := q.idx p
    Related (q.fields e) (e.c p) (q.P i) ((q.w i).c p) (e.D (q.w i) p) := by
  have hd := (q.w (q.idx p)).left e (q.mem p) hp
  constructor <;> dsimp only [fields,up,down,Tfield,pt,chart] <;> rw [e.c.left_inv hp]
  · exact fun _ _ => rfl
  · exact fun _ => (hd _).symm
  · exact hd _

include hp in
theorem change (i : K) (hi : p ∈ (q.w i).c.source) :
    Related (q.fields e) (e.c p) (q.P i) ((q.w i).c p) (e.D (q.w i) p) := by
  have a := q.preserve (q.idx p) i 1 p (q.mem p) (by rwa [one_smul])
  rw [one_smul] at a
  have c := a.comp (q.selected e hp)
  have hr : (q.w (q.idx p)).run (q.w i) 1 = (q.w i).c ∘ (q.w (q.idx p)).c.symm := by
    funext x; simp [Window.run]
  unfold Window.push at c
  rw [hr] at c
  rw [← e.tower (q.w (q.idx p)) (q.w i) hp (q.mem p) hi]
  exact c

include hp in
theorem acts {t : T} (ht : t • p ∈ d.c.source) :
    Related (q.fields e) (e.c p) (q.fields d) (d.c (t • p)) (e.push d t p) := by
  let i := q.idx p
  let j := q.idx (t • p)
  have a := (q.preserve i j t p (q.mem p) (q.mem _)).comp (q.change e hp i (q.mem p))
  apply Related.cancel _ (q.change d ht j (q.mem _)) (d.left (q.w j) ht (q.mem _)).injective
  rw [e.pushAfter d (q.w j) hp q.joint ht (q.mem _)]
  rwa [e.pushBefore (q.w i) (q.w j) hp (q.mem p) q.joint (q.mem (t • p))] at a

include hp in
theorem exchange (hd : p ∈ d.c.source) :
    Related (q.fields e) (e.c p) (q.fields d) (d.c p) (e.D d p) := by
  have hr : e.run d 1 = d.c ∘ e.c.symm := by funext x; simp [Window.run]
  simpa [Window.D,Window.push,hr] using q.acts e d hp (t:=1) (by rwa [one_smul])

include hp in
theorem localLaws : Laws (q.fields e) (e.c p) (r p) := by
  let i := q.idx p
  let a := q.w i
  have hi : p ∈ a.c.source := q.mem p
  let f := a.c ∘ e.c.symm
  let g := e.c ∘ a.c.symm
  have eq : f (e.c p) = a.c p := by simp [f,e.c.left_inv hp]
  have hf := e.smooth a hp hi
  have hg : ContDiffAt ℝ ∞ g (f (e.c p)) := by rw [eq]; exact a.smooth e hi hp
  have hq : Laws (q.P i) (f (e.c p)) (r p) := by rw [eq]; exact q.laws i p hi
  have ev : ∀ᶠ x in 𝓝 (e.c p), x ∈ e.c.target ∧ e.c.symm x ∈ a.c.source := by
    have q : e.c.symm (e.c p) ∈ a.c.source := by rwa [e.c.left_inv hp]
    filter_upwards [e.c.open_target.mem_nhds (e.c.map_source hp),
      (e.backward (e.c.map_source hp)).continuousAt (a.c.open_source.mem_nhds q)] with x hx h using ⟨hx,h⟩
  refine hq.transfer hf ((hg.fderiv_right (m:=∞) (by simp)).comp _ hf) ?_ ?_ ?_
  · filter_upwards [ev] with x hx
    have l := e.left a (e.c.map_target hx.1) hx.2
    unfold Window.D at l
    rwa [e.c.right_inv hx.1] at l
  · simp only [Function.comp_apply,eq]
    exact a.left e hi hp
  · filter_upwards [ev] with x hx
    have l := q.change e (e.c.map_target hx.1) i hx.2
    unfold Window.D at l
    rwa [e.c.right_inv hx.1] at l

end Reference
end Geo.Transport
#print axioms Geo.Transport.Reference.acts
#print axioms Geo.Transport.Reference.localLaws

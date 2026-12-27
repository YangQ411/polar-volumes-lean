import Geo.TransportData
noncomputable section
namespace Geo.Transport
open Set Filter P2B P3A P3
open scoped ContDiff Topology Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 350000


namespace Reference

open Window Module
variable {Z X K U : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedSpace ℝ Z]
  [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [TopologicalSpace X] [ChartedSpace Z X] [IsManifold 𝓘(ℝ,Z) ∞ X] [MulAction T X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {b : E 3} {r : X → ℝ}
  (q : Reference Z X K U b r) {p : X}

structure Aligned (p : X) : Prop where
  dim : finrank ℂ Z = 3
  unit : r p = 1
  metric : ∀ x y, (q.fields (std Z p)).G (chartAt Z p p) x y = (inner ℂ x y).re
  complex : ∀ x, (q.fields (std Z p)).J (chartAt Z p p) x = Complex.I • x

variable {q} (h : q.Aligned p)

include h in
theorem Aligned.fixed (g : MulAction.stabilizer T p) :
    let L := jet (Forward.atlas q.joint) p g.val
    (∀ x, ‖L x‖ = ‖x‖) ∧ ∀ x, L (Complex.I • x) = Complex.I • L x := by
  let e := std Z p
  have hp : p ∈ e.c.source := mem_chart_source _ _
  have hg : g.val • p = p := g.property
  have ha := q.acts e e hp (t:=g.val) (by rwa [hg])
  rw [hg] at ha
  let L := e.push e g.val p
  constructor
  · intro x
    have eq : (inner ℂ (L x) (L x)).re = (inner ℂ x x).re :=
      (h.metric _ _).symm.trans ((ha.metric x x).trans (h.metric _ _))
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at eq
    change ((‖L x‖:ℂ)^2).re = ((‖x‖:ℂ)^2).re at eq
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at eq
    change ‖L x‖ = ‖x‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  · intro x
    exact (congrArg L (h.complex x).symm).trans ((ha.complex x).symm.trans (h.complex _))

def Aligned.base (h : q.Aligned p) : Base X Z where
  A := Forward.atlas q.joint
  p := p
  dim := h.dim
  v := ((std Z p).speed (chartAt Z p p)).toLinearMap
  velocity := (std Z p).velocity (mem_chart_source _ _) q.joint
  metric g := (h.fixed g).1
  complex g c x := by
    have cast (s : ℝ) (v : Z) : (s : ℂ) • v = s • v := algebraMap_smul ℂ s v
    rw [← Complex.re_add_im c,add_smul,add_smul,mul_smul,mul_smul,
      cast,cast,cast,cast,map_add,map_smul,map_smul,(h.fixed g).2]

variable {a : OpenPartialHomeomorph X Z} (ha : Good p a)

def good (ha : Good p a) : Window Z X Z := ⟨a,ha.fw,ha.bw⟩

include ha in
theorem identity : (std Z p).D (good ha) p = ContinuousLinearMap.id ℝ Z := by
  have eq := ha.der.mfderiv
  rw [ha.der.mdifferentiableAt.mfderiv_abuse,ModelWithCorners.range_eq_univ,
     fderivWithin_univ,writtenInExtChartAt] at eq
  exact eq

include h ha in
theorem Aligned.anchor :
    (∀ x, (q.fields (good ha)).J 0 x = Complex.I • x) ∧
    ∀ u, (good ha).speed 0 u = h.base.v u := by
  have ha' : p ∈ (good ha).c.source := ha.mem
  have h0 : (good ha).c p = 0 := ha.zero
  have t := q.exchange (std Z p) (good ha) (mem_chart_source _ _) ha'
  have s := (std Z p).sendD (good ha) (mem_chart_source _ _) ha' q.joint
  rw [identity ha,h0] at t s
  exact ⟨fun x => (t.complex x).trans (h.complex x),fun u => (s u).symm⟩

def Aligned.reps (h : q.Aligned p) (ha : Good p a) : Reps h.base b q.moment a where
  data x hx := q.data (good ha) (a.symm x) (a.map_target hx)
  form := (q.fields (good ha)).form
  smooth x hx := by
    have h := q.localLaws (good ha) (p:=a.symm x) (a.map_target hx)
    change Laws _ (a (a.symm x)) _ at h
    rw [a.right_inv hx] at h
    exact h.smooth.contDiffWithinAt
  primitive u x hx := ((q.smoothM (good ha) (x:=x) hx).clm_apply
      (contDiffAt_const (c:=u))).contDiffWithinAt
  point _ hx := a.right_inv hx
  reeb _ _ := rfl
  omega _ _ := rfl
  unit _ := by
    change r (a.symm 0) = 1
    rw [← ha.zero,a.left_inv ha.mem,h.unit]
  complex hx v := by
    change (q.fields (good ha)).J (a (a.symm 0)) v = _
    rw [a.right_inv hx,(h.anchor ha).1]
  base _ _ := (h.anchor ha).2 _
  action _ _ _ := EventuallyEq.rfl
  eval x hx u := by
    have g := q.germ (good ha) (p:=a.symm x) (a.map_target hx) u
    have eq : (good ha).c (a.symm x) = x := a.right_inv hx
    rw [eq] at g
    exact g

def Aligned.unitData (h : q.Aligned p) : AtUnit h.base b q.moment r where
  chart := rfl
  two := Forward.two q.joint
  translate := Forward.translate q.joint
  C y := q.data (std Z y) y (mem_chart_source _ _)
  radius _ := rfl
  unit := h.unit
  reeb _ := rfl
  base _ := rfl
  evaluation y u := q.evaluate (std Z y) (mem_chart_source _ _) u
  push g y := (std Z y).push (std Z (g • y)) g y
  radial g y := (q.acts (std Z y) (std Z (g • y)) (mem_chart_source _ _)
    (t:=g) (mem_chart_source _ _)).radial
  commute g y := (std Z y).send (std Z (g • y)) (mem_chart_source _ _) q.joint
    (t:=g) (mem_chart_source _ _)
  preserve g y := (q.acts (std Z y) (std Z (g • y)) (mem_chart_source _ _)
    (t:=g) (mem_chart_source _ _)).form
  tensors _ := h.reps
  origin _ := rfl
  curve _ _ := EventuallyEq.rfl
  derivative _ _ := rfl
  transport a ha x hx := by
    let e := std Z (a.symm x)
    let d := good ha
    have hy : a.symm x ∈ e.c.source := mem_chart_source _ _
    have hd : a.symm x ∈ d.c.source := a.map_target hx
    have ex : d.c (a.symm x) = x := a.right_inv hx
    have t := q.exchange e d hy hd
    have s := e.sendD d hy hd q.joint
    refine ⟨rfl,?_,?_,t.complex,t.metric⟩
    · have v := t.radial.symm
      rw [ex] at v
      exact v
    · rw [ex] at s
      exact fun u => (s u).symm
  adapted := ⟨rfl,fun _ => rfl,h.metric,h.complex⟩

end Reference
end Geo.Transport
#print axioms Geo.Transport.Reference.Aligned.unitData

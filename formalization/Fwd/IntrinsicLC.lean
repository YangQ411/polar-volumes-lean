import Results.GaussTrace
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 32768
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev T (V : Type) := ℝ × V
abbrev Metric (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V → V →L[ℝ] V →L[ℝ] ℝ
abbrev Conn (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V → V →L[ℝ] V →L[ℝ] V
def rad : T V := (1,0)
def hor (x : V) : T V := (0,x)
def leaf (x : V) : T V := (1,x)
def G (g : Metric V) (p u v : T V) := u.1 * v.1 + p.1^2 * g p.2 u.2 v.2
def dG (g : Metric V) (p w u v : T V) :=
  2 * p.1 * w.1 * g p.2 u.2 v.2 + p.1^2 * fderiv ℝ (fun x => g x u.2 v.2) p.2 w.2
def region (s : Set V) : Set (T V) := {p | 0 < p.1 ∧ p.2 ∈ s}
def gamma (C : Conn (T V)) (x u v : V) := (C (leaf x) (hor u) (hor v)).2

/-- Coordinate data for the cone's torsion-free metric connection. No level connection,
    level curvature or level Einstein hypothesis is included. -/
structure Cone (s : Set V) (g : Metric V) (C : Conn (T V)) : Prop where
  opened : IsOpen s
  smooth : ∀ x ∈ s, ContDiffAt ℝ ∞ g x
  symm : ∀ x ∈ s, ∀ u v, g x u v = g x v u
  pos : ∀ x ∈ s, ∀ u : V, u ≠ 0 → 0 < g x u u
  regular : ∀ p ∈ region s, ContDiffAt ℝ ∞ C p
  torsion : ∀ p ∈ region s, ∀ u v, C p u v = C p v u
  compatible : ∀ p ∈ region s, ∀ w u v,
    fderiv ℝ (fun z => G g z u v) p w =
      G g p (C p w u) v + G g p u (C p w v)

variable {s : Set V} {g : Metric V} {C : Conn (T V)}
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem within {x : V} (hx : x ∈ s) : leaf x ∈ region s := ⟨one_pos,hx⟩

theorem dG_eq (h : Cone s g C) {p : T V} (hp : p ∈ region s) (w u v : T V) :
    fderiv ℝ (fun z => G g z u v) p w = dG g p w u v := by
  have e := ((h.smooth p.2 hp.2).differentiableAt (by simp)).clm_apply
    (differentiableAt_const (c := u.2))
  have d : DifferentiableAt ℝ (fun x => g x u.2 v.2) p.2 :=
    e.clm_apply (differentiableAt_const (c := v.2))
  have a := (hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).pow 2
  have b := d.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜:=ℝ) (p:=p))
  have t := (a.mul b).const_add (u.1 * v.1)
  unfold G dG
  refine (congrArg (fun D : T V →L[ℝ] ℝ => D w) t.fderiv).trans ?_
  simp
  <;> ring

theorem koszul (h : Cone s g C) {p : T V} (hp : p ∈ region s) (w u v : T V) :
    2 * G g p (C p w u) v = dG g p w u v + dG g p u w v - dG g p v w u := by
  have sym (x y : T V) : G g p x y = G g p y x := by
    unfold G
    rw [h.symm _ hp.2 x.2 y.2,mul_comm x.1]
  have e (a b c) : dG g p a b c = G g p (C p a b) c + G g p (C p a c) b := by
    rw [← dG_eq h hp,h.compatible _ hp,sym b (C p a c)]
  rw [e,e,e,h.torsion _ hp u w,h.torsion _ hp v w,h.torsion _ hp v u]
  ring

theorem horizontal (h : Cone s g C) {p : T V} (hp : p ∈ region s) (u v : V) :
    (C p (hor u) (hor v)).1 = -p.1 * g p.2 u v := by
  have e := koszul h hp (hor u) (hor v) rad
  simp [G,dG,hor,rad] at e
  unfold hor
  linarith

theorem radial (h : Cone s g C) {p : T V} (hp : p ∈ region s) (u : T V) :
    (C p rad u).1 = 0 := by
  have e := koszul h hp rad u rad
  simp [G,dG,rad] at e
  exact e

theorem mixed (h : Cone s g C) {p : T V} (hp : p ∈ region s) (u : T V) :
    C p rad u = hor (p.1⁻¹ • u.2) := by
  apply Prod.ext (radial h hp u)
  let a := (C p rad u).2
  have e (v : V) : g p.2 a v = p.1⁻¹ * g p.2 u.2 v := by
    have t := koszul h hp rad u (hor v)
    simp [G,dG,rad,hor] at t
    apply mul_left_cancel₀ (show p.1 ≠ 0 from hp.1.ne')
    rw [← mul_assoc,mul_inv_cancel₀ hp.1.ne',one_mul]
    apply mul_left_cancel₀ (show p.1 ≠ 0 from hp.1.ne')
    unfold a rad
    linarith
  change a = _
  by_contra hne
  have b := h.pos _ hp.2 _ (sub_ne_zero.mpr hne)
  change 0 < g p.2 (a - p.1⁻¹ • u.2) (a - p.1⁻¹ • u.2) at b
  rw [map_sub (g p.2),sub_apply,e,map_smul (g p.2),smul_apply,smul_eq_mul,sub_self] at b
  exact lt_irrefl _ b

theorem levelLC (h : Cone s g C) {x : V} (hx : x ∈ s) (w u v : V) :
    gamma C x w u = gamma C x u w ∧
    fderiv ℝ (fun y => g y u v) x w =
      g x (gamma C x w u) v + g x u (gamma C x w v) := by
  constructor
  · unfold gamma
    rw [h.torsion _ (within hx)]
  · have e := h.compatible _ (within hx) (hor w) (hor u) (hor v)
    rw [dG_eq h (within hx)] at e
    simpa [G,dG,hor,leaf,gamma] using e

#check koszul
#print axioms koszul
#check horizontal
#print axioms horizontal
#check mixed
#print axioms mixed
#check levelLC
#print axioms levelLC
end Fwd.Warp

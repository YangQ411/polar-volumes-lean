import Fwd.IntrinsicCurve
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Fwd.Warp
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 32768
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {g : Metric V} {C : Conn (T V)} {x : V}

abbrev ComplexField (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  T V → T V →L[ℝ] T V

structure Parallel (s : Set V) (g : Metric V) (C : Conn (T V))
    (J : ComplexField V) : Prop where
  smooth : ∀ p ∈ region s, ContDiffAt ℝ ∞ J p
  sq : ∀ p ∈ region s, ∀ u, J p (J p u) = -u
  orth : ∀ p ∈ region s, ∀ u v, G g p (J p u) (J p v) = G g p u v
  parallel : ∀ p ∈ region s, ∀ u v, fderiv ℝ (fun q => J q v) p u + C p u (J p v) =
    J p (C p u v)

def xi (J : ComplexField V) (x : V) := (J (leaf x) rad).2
def eta (g : Metric V) (J : ComplexField V) (x : V) := g x (xi J x)
def alt (a : V → V →L[ℝ] ℝ) (x u v : V) :=
  fderiv ℝ (fun t => a t v) x u - fderiv ℝ (fun t => a t u) x v

variable {J : ComplexField V}

theorem skew (hJ : Parallel s g C J) (hx : x ∈ s) (u v : T V) :
    G g (leaf x) (J (leaf x) u) v = -G g (leaf x) u (J (leaf x) v) := by
  have e := hJ.orth _ (within hx) u (J (leaf x) v)
  rw [hJ.sq _ (within hx)] at e
  simp [G] at e ⊢
  linarith

theorem tangent (hJ : Parallel s g C J) (hx : x ∈ s) :
    J (leaf x) rad = hor (xi J x) := by
  have e := skew hJ hx rad rad
  simp [G,rad] at e
  refine Prod.ext ?_ rfl
  unfold rad hor
  linarith

theorem unit (hJ : Parallel s g C J) (hx : x ∈ s) : eta g J x (xi J x) = 1 := by
  have e := hJ.orth _ (within hx) rad rad
  rw [tangent hJ hx] at e
  simpa [eta,G,leaf,hor,rad] using e

theorem smoothXi (hJ : Parallel s g C J) (hx : x ∈ s) :
    ContDiffAt ℝ ∞ (xi J) x := by
  have h : ContDiffAt ℝ ∞ leaf x := by unfold leaf; fun_prop
  exact (((hJ.smooth _ (within hx)).comp x h).clm_apply contDiffAt_const).snd

theorem nablaXi (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s) (u : V) :
    fderiv ℝ (xi J) x u + gamma C x u (xi J x) = (J (leaf x) (hor u)).2 := by
  have D : DifferentiableAt ℝ (fun t => J t rad) (leaf x) :=
    ((hJ.smooth _ (within hx)).differentiableAt (by simp)).clm_apply (differentiableAt_const (c:=rad))
  have eq : fderiv ℝ (xi J) x u =
      (fderiv ℝ (fun t => J t rad) (leaf x) (hor u)).2 := by
    refine (diffLeaf D.snd u).trans ?_
    exact congrArg (fun b : T V →L[ℝ] V => b (hor u)) D.hasFDerivAt.snd.fderiv
  have e := hJ.parallel _ (within hx) (hor u) rad
  rw [tangent hJ hx,h.torsion _ (within hx) (hor u) rad,mixed h (within hx)] at e
  have hu : hor ((leaf x).1⁻¹ • (hor u).2) = hor u := by simp [hor,leaf]
  rw [hu] at e
  rw [eq]
  exact congrArg Prod.snd e

theorem metricDerivative (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s)
    (u v : V) :
    fderiv ℝ (fun t => eta g J t v) x u =
      g x (J (leaf x) (hor u)).2 v + eta g J x (gamma C x u v) := by
  have A := ((h.smooth _ hx).differentiableAt (by simp)).hasFDerivAt
  have B := ((smoothXi hJ hx).differentiableAt (by simp)).hasFDerivAt
  have e := ((A.clm_apply B).clm_apply (hasFDerivAt_const (𝕜:=ℝ) (c:=v) (x:=x))).fderiv
  have e' := ((A.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (c:=xi J x) (x:=x))).clm_apply
    (hasFDerivAt_const (𝕜:=ℝ) (c:=v) (x:=x))).fderiv
  have t := (levelLC h hx u (xi J x) v).2
  rw [e'] at t
  unfold eta
  rw [e,← nablaXi h hJ hx u]
  simp at t ⊢
  linarith

theorem exterior (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s) (u v : V) :
    alt (eta g J) x u v = 2 * g x (J (leaf x) (hor u)).2 v := by
  have e := skew hJ hx (hor u) (hor v)
  simp [G,leaf,hor] at e
  unfold alt
  rw [metricDerivative h hJ hx,metricDerivative h hJ hx,(levelLC h hx u v v).1,
    h.symm _ hx (J (leaf x) (hor v)).2 u]
  unfold hor leaf
  linarith

#check tangent
#print axioms tangent
#check nablaXi
#print axioms nablaXi
#check exterior
#print axioms exterior

theorem etaNormal (hJ : Parallel s g C J) (hx : x ∈ s) (u : V) :
    (J (leaf x) (hor u)).1 = -eta g J x u := by
  have e := skew hJ hx rad (hor u)
  rw [tangent hJ hx] at e
  simp [G,leaf,hor,rad] at e
  unfold eta leaf hor
  linarith

theorem reeb (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s) (u : V) :
    (eta g J x u = 1 ∧ ∀ w, alt (eta g J) x u w = 0) ↔ u = xi J x := by
  constructor
  · rintro ⟨e,d⟩
    have k : J (leaf x) (hor u) = -rad := by
      apply Prod.ext
      · rw [etaNormal hJ hx,e]
        rfl
      · rw [Prod.snd_neg,show (rad : T V).2 = 0 from rfl,neg_zero]
        by_contra hn
        have pos := h.pos _ hx _ hn
        have ee := d (J (leaf x) (hor u)).2
        rw [exterior h hJ hx] at ee
        linarith
    have k' := congrArg (J (leaf x)) k
    rw [hJ.sq _ (within hx),map_neg,neg_inj] at k'
    exact congrArg Prod.snd k'
  · rintro rfl
    refine ⟨unit hJ hx,fun w => ?_⟩
    rw [exterior h hJ hx,← tangent hJ hx,hJ.sq _ (within hx)]
    simp [rad]

theorem contact (h : Cone s g C) (hJ : Parallel s g C J) (hx : x ∈ s)
    (u : V) (hu : u ≠ 0) (he : eta g J x u = 0) :
    ∃ w, eta g J x w = 0 ∧ 0 < alt (eta g J) x u w := by
  let w := (J (leaf x) (hor u)).2
  have k : J (leaf x) (hor u) = hor w := by
    apply Prod.ext
    · rw [etaNormal hJ hx,he,neg_zero]
      rfl
    · rfl
  refine ⟨w,?_,?_⟩
  · have e := etaNormal hJ hx w
    rw [← k,hJ.sq _ (within hx)] at e
    simpa [hor] using e.symm
  · have e := hJ.orth _ (within hx) (hor u) (hor u)
    rw [k] at e
    simp [G,leaf,hor] at e
    rw [exterior h hJ hx,k]
    change 0 < 2 * g x w w
    rw [e]
    exact mul_pos (by norm_num) (h.pos _ hx u hu)

#check reeb
#print axioms reeb
#check contact
#print axioms contact

end Fwd.Warp

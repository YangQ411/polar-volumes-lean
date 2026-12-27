import Extremal.TraceBase
import Geo.TransportFlow
import Geo.TransportReference
noncomputable section
namespace Extremal
open Set Filter Fwd.Warp 
open scoped ContDiff Topology
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 700
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Geo Geo.Transport

private theorem reorder4 {a b c d : ℝ} (h : a + b + c + d = 0) :
    c + a + (d + b) = 0 := by linarith

private theorem metric_dG {G : Metric V} {p : V}
    (dG : DifferentiableAt ℝ G p) (u v w : V) :
    fderiv ℝ (fun z => G z u v) p w = fderiv ℝ G p w u v := by
  have dc (a : V) := hasFDerivAt_const (𝕜:=ℝ) a p
  rw [((dG.hasFDerivAt.clm_apply (dc u)).clm_apply (dc v)).fderiv]
  simp

private theorem metric_orbit {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {B D : ℝ → V}
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b d : V} {c : ℝ} 
    (da : HasDerivAt A a 0) (db : HasDerivAt B b 0) (dd : HasDerivAt D d 0)
    (ev : (fun _ => c) =ᶠ[𝓝 (0:ℝ)] (fun t => A t (B t) (D t))) :
    a (B 0) (D 0) + A 0 b (D 0) + A 0 (B 0) d = 0 := by
  have h := (((da.clm_apply db).clm_apply dd).congr_of_eventuallyEq ev).unique
    (hasDerivAt_const (0 : ℝ) c)
  exact h

/-- Derivative of a metric along the infinitesimal generator in a smooth isometric action. -/
theorem skew_generator {G : Metric V} {C : Conn V} {X : V → V} {p : V}
    {γ : ℝ → V} {B : ℝ → V →L[ℝ] V} (dG : DifferentiableAt ℝ G p)
    (compat : ∀ u v, fderiv ℝ (fun q => G q u v) p (X p) =
      G p (C p (X p) u) v + G p u (C p (X p) v))
    (hγ : γ 0 = p) (hg : HasDerivAt γ (X p) 0)
    (hB : ∀ v, B 0 v = v)
    (hb : ∀ v, HasDerivAt (fun t => B t v) (fderiv ℝ X p v) 0)
    (hp : ∀ᶠ t in 𝓝 0, ∀ u v, G (γ t) (B t u) (B t v) = G p u v) :
    ∀ u v, G p (nab C X p u) v + G p u (nab C X p v) = 0 := by
  intro u v
  have h' := compat u v
  rw [metric_dG (G:=G) dG] at h'
  have hm := dG.hasFDerivAt
  rw [← hγ] at hm
  have hder := HasFDerivAt.comp_hasDerivAt (l:=G) (l':=fderiv ℝ G (γ 0)) (f:=γ) (f':=X p) (0:ℝ) hm hg
  have he := metric_orbit (V:=V) (A:=G ∘ γ) (B:=fun t => B t u) (D:=fun t => B t v) (a:=fderiv ℝ G (γ 0) (X p)) (b:=fderiv ℝ X p u) (d:=fderiv ℝ X p v) (c:=G p u v) hder (hb u) (hb v)
    (hp.mono fun t ht => (ht u v).symm)
  simp only [Function.comp_apply,hγ,hB,h'] at he
  unfold nab
  rw [add_apply,add_apply,map_add,add_apply,map_add]
  exact reorder4 he

theorem hol_generator {J : V → V →L[ℝ] V} {C : Conn V} {X : V → V} {p : V}
    {γ : ℝ → V} {B : ℝ → V →L[ℝ] V} (dJ : DifferentiableAt ℝ J p)
    (dX : DifferentiableAt ℝ X p)
    (par : ∀ w v, fderiv ℝ (fun z => J z v) p w + C p w (J p v) = J p (C p w v))
    (sym : ∀ w v, C p w v = C p v w)
    (hγ : γ 0 = p) (hg : HasDerivAt γ (X p) 0)
    (hB : ∀ v, B 0 v = v)
    (hb : ∀ v, HasDerivAt (fun t => B t v) (fderiv ℝ X p v) 0)
    (hp : ∀ᶠ t in 𝓝 0, ∀ u, J (γ t) (B t u) = B t (J p u)) :
    nab C (fun q => -(J q (X q))) p = -((nab C X p).comp (J p)) := by
  apply ContinuousLinearMap.ext
  intro v
  have hp' (u v : V) : fderiv ℝ J p u v + C p u (J p v) = J p (C p u v) := by
    have h := par u v
    rw [(dJ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) v p)).fderiv] at h
    simpa using h
  have hm := dJ.hasFDerivAt
  rw [← hγ] at hm
  have d := (hm.comp_hasDerivAt 0 hg).clm_apply (hb v)
  have ev : (fun t => B t (J p v)) =ᶠ[𝓝 (0:ℝ)] (fun t => J (γ t) (B t v)) :=
    hp.mono (fun t ht => (ht v).symm)
  have he := (d.congr_of_eventuallyEq ev).unique (hb (J p v))
  simp only [Function.comp_apply,hγ,hB] at he
  have he₁ := hp' v (X p)
  rw [sym v (X p),sym v (J p (X p))] at he₁
  have dt := (dJ.hasFDerivAt.clm_apply dX.hasFDerivAt).neg
  unfold nab
  erw [dt.fderiv]
  have e := he₁.trans (hp' (X p) v).symm
  simp only [add_apply,neg_apply,map_neg,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply,← he]
  rw [← neg_add, neg_inj]
  exact (add_assoc _ _ _).trans ((congrArg (_ + ·) e).trans (by abel))

open P2B P3A
variable {Z N K : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace N] [ChartedSpace Z N] [MulAction P2B.T N]
  {b : E 3} {r : N → ℝ}

def negField (q : Reference Z N K V b r) (i : K) (u : E 3) (x : V) :=
  -((q.P i).J x ((q.w i).speed x u))

theorem negField_smooth (q : Reference Z N K V b r) {i : K} {x : V} (hx : x ∈ (q.w i).c.target)
    (u : E 3) : ContDiffAt ℝ ∞ (negField q i u) x := by
  have hj := (q.laws i _ ((q.w i).c.map_target hx)).smoothJ
  rw [(q.w i).c.right_inv hx] at hj
  exact (hj.clm_apply (((q.w i).smoothSpeed q.joint hx).clm_apply contDiffAt_const)).neg

theorem both_generator [FiniteDimensional ℝ V] (q : Reference Z N K V b r) {i : K} {x : V}
    (hx : x ∈ (q.w i).c.target) {C : Conn V}
    (sym : ∀ w v, C x w v = C x v w)
    (par : ∀ w v, fderiv ℝ (fun z => (q.P i).J z v) x w + C x w ((q.P i).J x v) = (q.P i).J x (C x w v))
    (compat : ∀ w u v, fderiv ℝ (fun z => (q.P i).G z u v) x w =
      (q.P i).G x (C x w u) v + (q.P i).G x u (C x w v)) (u : E 3) :
    let X := fun z => (q.w i).speed z u
    nab C (negField q i u) x = -((nab C X x).comp ((q.P i).J x)) ∧ div C X x = 0 := by
  let e := q.w i
  let p := e.c.symm x
  have hp : p ∈ e.c.source := e.c.map_target hx
  have hp' : e.c p = x := e.c.right_inv hx
  have law := q.laws i p hp
  change Laws (q.P i) (e.c p) _ at law
  rw [hp'] at law
  let X := fun z => e.speed z u
  let B := e.along x u
  let γ := fun t => e.c (P2B.orbit u t • p)
  have hg : HasDerivAt γ (X x) 0 := by
    have d := e.velocity hp q.joint u
    rw [hp'] at d
    exact d
  have h0 : γ 0 = x := by
    change e.c (expV ((0:ℝ) • u) • p) = x
    rw [zero_smul,expV_zero,one_smul,hp']
  have hb : ∀ v, HasDerivAt (fun t => B t v) (fderiv ℝ X x v) 0 := e.mixed q.joint hx u
  have hb0 : ∀ v, B 0 v = v := e.unit hx u
  have ev : ∀ᶠ t in 𝓝 0, Related (q.P i) x (q.P i) (γ t) (B t) := by
    filter_upwards [Window.orbitNear p u q.joint (e.c.open_source.mem_nhds hp)] with t ht
    have r := q.preserve i i (P2B.orbit u t) p hp ht
    change Related (q.P i) (e.c p) (q.P i) (γ t) (fderiv ℝ (e.run e (P2B.orbit u t)) (e.c p)) at r
    rw [hp'] at r
    exact r
  have dx : DifferentiableAt ℝ X x := ((e.smoothSpeed q.joint hx).clm_apply contDiffAt_const).differentiableAt (by simp)
  exact ⟨hol_generator (B:=B) (C:=C) (X:=X) (law.smoothJ.differentiableAt (by simp)) dx par sym h0 hg hb0 hb
      (ev.mono fun _ h => h.complex),
      skew_trace law.positive (skew_generator (B:=B) (C:=C) (X:=X) (law.smoothG.differentiableAt (by simp)) (compat _)
        h0 hg hb0 hb (ev.mono fun _ h => h.metric))⟩
end Extremal

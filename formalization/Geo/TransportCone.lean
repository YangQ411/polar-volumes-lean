import Geo.Transport
import Geo.TransportUnit

noncomputable section
namespace Geo.Transport
open Fwd.Warp Set Filter Module
open scoped ContDiff Topology
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 800000

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Tensors (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  G : Metric V
  J : V → V →L[ℝ] V
  R : V → V

def Tensors.form (P : Tensors V) (x : V) := (P.G x).comp (P.J x)

structure Laws (P : Tensors V) (x : V) (r : ℝ) : Prop where
  pos : 0 < r
  smoothG : ContDiffAt ℝ ∞ P.G x
  smoothJ : ContDiffAt ℝ ∞ P.J x
  smoothR : ContDiffAt ℝ ∞ P.R x
  sym : ∀ u v, P.G x u v = P.G x v u
  positive : ∀ u : V, u ≠ 0 → 0 < P.G x u u
  sq : ∀ u, P.J x (P.J x u) = -u
  iso : ∀ u v, P.G x (P.J x u) (P.J x v) = P.G x u v
  norm : P.G x (P.R x) (P.R x) = r^2
  connection : ∃ Γ : V → V → V, (∀ u v, Γ u v = Γ v u) ∧
    (∀ w u v, fderiv ℝ P.form x w u v = P.form x (Γ w u) v + P.form x u (Γ w v)) ∧
    ∀ w, fderiv ℝ P.R x w + Γ w (P.R x) = w

variable {P : Tensors V} {x : V} {r : ℝ}

theorem Laws.smooth (h : Laws P x r) : ContDiffAt ℝ ∞ P.form x :=
  h.smoothG.clm_comp h.smoothJ

theorem Laws.frame [FiniteDimensional ℝ V] (h : Laws P x r) (dim : finrank ℝ V = 6) :
    ∃ A : V ≃L[ℝ] Model, (∀ u v, (inner ℂ (A u) (A v)).re = P.G x u v) ∧
      ∀ u, A (P.J x u) = Complex.I • A u := by
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := {
    toFun := fun u => (P.G x u).toLinearMap
    map_add' := fun u v => LinearMap.ext fun z => by simp
    map_smul' := fun a u => LinearMap.ext fun z => by simp }
  obtain ⟨A,ha,hj⟩ := unitaryFrame dim B (P.J x).toLinearMap h.sym h.positive h.sq h.iso
  exact ⟨A.toContinuousLinearEquiv,ha,hj⟩

def radialMap (p : T U) := p.1 • (rad : T U)

def metric (g : Metric U) (p : T U) : T U →L[ℝ] T U →L[ℝ] ℝ :=
  let a := ContinuousLinearMap.fst ℝ ℝ U
  let b := ContinuousLinearMap.snd ℝ ℝ U
  (ContinuousLinearMap.toSpanSingleton ℝ (a : T U →L[ℝ] ℝ)).comp a +
    p.1^2 • (((ContinuousLinearMap.compL ℝ (T U) U ℝ).flip b).comp ((g p.2).comp b))

@[simp] theorem metric_eq (g : Metric U) (p u v : T U) : metric g p u v = G g p u v := rfl

def coneTensor (g : Metric U) (J : ComplexField U) : Tensors (T U) :=
  ⟨metric g,J,radialMap⟩

variable {s : Set U} {g : Metric U} {C : Conn (T U)} {J : ComplexField U}
    {p : T U} (h : Cone s g C) (j : Parallel s g C J) (hp : p ∈ region s)
private theorem scale {f : V → ℝ} {a : V → U} (hf : ContDiffAt ℝ ∞ f x)
    (ha : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (fun y => f y • a y) x := hf.smul ha

include h hp in
theorem smoothMetric : ContDiffAt ℝ ∞ (metric g) p := by
  let b := ContinuousLinearMap.snd ℝ ℝ U
  let a := (ContinuousLinearMap.compL ℝ (T U) U ℝ).flip b
  have ds : ContDiffAt ℝ ∞ (fun x : T U => x.1 ^ 2) p := by fun_prop
  have dg : ContDiffAt ℝ ∞ (fun x : T U => (g x.2).comp b) p :=
    ((h.smooth _ hp.2).comp p contDiffAt_snd).clm_comp contDiffAt_const
  have db := (contDiffAt_const (c:=a)).clm_comp dg
  exact contDiffAt_const.add (scale ds db)

include h hp in
theorem radialDerivative (w : T U) :
    fderiv ℝ radialMap p w + C p w (radialMap p) = w := by
  have hd : HasFDerivAt radialMap
      ((ContinuousLinearMap.toSpanSingleton ℝ (rad : T U)).comp (ContinuousLinearMap.fst ℝ ℝ U)) p :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (rad : T U)).comp (ContinuousLinearMap.fst ℝ ℝ U)).hasFDerivAt
  rw [hd.fderiv,radialMap,map_smul,h.torsion _ hp,mixed h hp]
  change w.1 • rad + p.1 • hor (p.1⁻¹ • w.2) = w
  simp [rad,hor,smul_inv_smul₀ hp.1.ne']

include h j hp in
theorem parallelForm (w u v : T U) :
    fderiv ℝ (coneTensor g J).form p w u v =
      (coneTensor g J).form p (C p w u) v + (coneTensor g J).form p u (C p w v) := by
  let a := metric g
  have da := ((smoothMetric h hp).differentiableAt (by simp)).hasFDerivAt
  have dj := ((j.smooth _ hp).differentiableAt (by simp)).hasFDerivAt
  have dc (x : T U) : HasFDerivAt (fun _ : T U => x) 0 p := hasFDerivAt_const (𝕜:=ℝ) x p
  have dm (x y : T U) : fderiv ℝ a p w x y = G g p (C p w x) y + G g p x (C p w y) := by
    have de := ((da.clm_apply (dc x)).clm_apply (dc y)).fderiv
    have e := h.compatible p hp w x y
    change fderiv ℝ (fun z => metric g z x y) p w = _ at e
    rw [de] at e
    simpa [a] using e
  have jp := j.parallel p hp w u
  rw [(dj.clm_apply (dc u)).fderiv] at jp
  have jp' : fderiv ℝ J p w u + C p w (J p u) = J p (C p w u) := by simpa using jp
  change fderiv ℝ (fun z => (a z).comp (J z)) p w u v =
    a p (J p (C p w u)) v + a p (J p u) (C p w v)
  rw [(da.clm_comp dj).fderiv,← jp',map_add,add_apply]
  simp only [add_apply,ContinuousLinearMap.comp_apply]
  change a p (fderiv ℝ J p w u) v + fderiv ℝ a p w (J p u) v = _
  rw [dm]
  change _ + (a p (C p w (J p u)) v + a p (J p u) (C p w v)) = _
  abel

include h j hp in
theorem coneLaws : Laws (coneTensor g J) p p.1 := by
  refine ⟨hp.1,smoothMetric h hp,j.smooth _ hp,?_,?_,?_,j.sq _ hp,j.orth _ hp,?_,
    ⟨fun u v => C p u v,h.torsion _ hp,parallelForm h j hp,radialDerivative h hp⟩⟩
  · change ContDiffAt ℝ ∞ (fun z : T U => z.1 • (rad : T U)) p
    exact contDiffAt_fst.smul contDiffAt_const
  · intro u v
    change G g p u v = G g p v u
    rw [G,G,h.symm _ hp.2,mul_comm u.1]
  · intro u hu
    change 0 < u.1*u.1 + p.1^2 * g p.2 u.2 u.2
    by_cases hz : u.2 = 0
    · have hn : u.1 ≠ 0 := fun he => hu (Prod.ext he hz)
      simp [hz,mul_self_pos.mpr hn]
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
        (mul_pos (pow_pos hp.1 _) (h.pos _ hp.2 _ hz))
  · change G g p (radialMap p) (radialMap p) = _
    simp [G,radialMap,rad,pow_two]

include h j hp in
theorem radialReeb : J p (radialMap p) = hor (xi J p.2) := by
  let F : ℝ → T U := fun r => r • J (r,p.2) rad
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt F 0 r := by
    have ht : (r,p.2) ∈ region s := ⟨hr,hp.2⟩
    have da : DifferentiableAt ℝ (fun z => J z rad) (r,p.2) :=
      ((j.smooth _ ht).differentiableAt (by simp)).clm_apply (differentiableAt_const (c:=rad))
    have db : HasDerivAt (fun t : ℝ => (t,p.2)) rad r :=
      (hasDerivAt_id' r).prodMk (hasDerivAt_const r _)
    have dc := (hasDerivAt_id' r).smul (da.hasFDerivAt.comp_hasDerivAt r db)
    have e := j.parallel _ ht rad rad
    rw [mixed h ht,mixed h ht] at e
    have he : (J (r,p.2) rad).1 = 0 := by
      have t := j.orth _ ht rad (J (r,p.2) rad)
      rw [j.sq _ ht] at t
      simp [G,rad] at t ⊢
      linarith
    simp only [show (rad : T U).2 = 0 from rfl, smul_zero, show hor (0 : U) = 0 from rfl,map_zero] at e
    rw [eq_neg_of_add_eq_zero_left e] at dc
    have eq : r • hor (r⁻¹ • (J (r,p.2) rad).2) = J (r,p.2) rad := by
      apply Prod.ext
      · rw [he]; simp [hor]
      · change r • r⁻¹ • _ = _
        rw [smul_inv_smul₀ hr.ne']
    simp [Function.comp_def,eq] at dc
    exact dc
  have de : DifferentiableOn ℝ F (Ioi 0) := fun r hr => (d r hr).differentiableAt.differentiableWithinAt
  have e : F p.1 = F 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    de (fun r hr => (d r hr).deriv) hp.1 (show (0:ℝ)<1 from one_pos)
  rw [radialMap,map_smul,← tangent j hp.2]
  simpa [F,leaf] using e

end Geo.Transport
#print axioms Geo.Transport.radialReeb
#print axioms Geo.Transport.coneLaws
#print axioms Geo.Transport.Laws.frame

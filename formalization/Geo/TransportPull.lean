import Geo.TransportCone

noncomputable section
namespace Geo.Transport
open Set Filter Module
open scoped ContDiff Topology
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 600000

variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Related (P : Tensors V) (x : V) (Q : Tensors U) (y : U) (L : V →L[ℝ] U) : Prop where
  metric : ∀ u v, Q.G y (L u) (L v) = P.G x u v
  complex : ∀ u, Q.J y (L u) = L (P.J x u)
  radial : L (P.R x) = Q.R y

variable {P : Tensors V} {x : V} {Q : Tensors U} {y : U} {L : V →L[ℝ] U}
    {S : Tensors W} {z : W} {K : U →L[ℝ] W}

theorem Related.form (h : Related P x Q y L) (u v : V) :
    Q.form y (L u) (L v) = P.form x u v := by
  change Q.G y (Q.J y (L u)) (L v) = _
  rw [h.complex,h.metric]
  rfl

theorem Related.comp (h : Related Q y S z K) (g : Related P x Q y L) :
    Related P x S z (K.comp L) := by
  refine ⟨fun a b => (h.metric _ _).trans (g.metric a b),fun a => ?_,?_⟩
  · simp only [ContinuousLinearMap.comp_apply,h.complex,g.complex]
  · simp only [ContinuousLinearMap.comp_apply,g.radial,h.radial]

theorem Related.cancel (h : Related P x S z (K.comp L)) (g : Related Q y S z K)
    (hi : Function.Injective K) : Related P x Q y L := by
  refine ⟨fun a b => (g.metric _ _).symm.trans (h.metric a b),fun a => hi ?_,hi ?_⟩
  · rw [← g.complex]; exact h.complex _
  · rw [g.radial]; exact h.radial

variable {f : V → U} {E : V → U →L[ℝ] V} {r : ℝ}

private theorem smoothPull (hq : Laws Q (f x) r) (hf : ContDiffAt ℝ ∞ f x)
    (he : ContDiffAt ℝ ∞ E x)
    (hl : ∀ᶠ a in 𝓝 x, Function.LeftInverse (E a) (fderiv ℝ f a))
    (h : ∀ᶠ a in 𝓝 x, Related P a Q (f a) (fderiv ℝ f a)) :
    ContDiffAt ℝ ∞ P.G x ∧ ContDiffAt ℝ ∞ P.J x ∧ ContDiffAt ℝ ∞ P.R x := by
  let D := fderiv ℝ f
  have d : ContDiffAt ℝ ∞ D x := hf.fderiv_right (by simp)
  have g : ContDiffAt ℝ ∞ (fun a => (Q.G (f a)).comp (D a)) x :=
    (hq.smoothG.comp x hf).clm_comp d
  let C := (ContinuousLinearMap.compL ℝ V U ℝ).flip
  have c := (C.contDiff.contDiffAt.comp x d).clm_comp g
  refine ⟨c.congr_of_eventuallyEq ?_, (he.clm_comp ((hq.smoothJ.comp x hf).clm_comp d)).congr_of_eventuallyEq ?_,
    (he.clm_apply (hq.smoothR.comp x hf)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h] with a ha
    exact ContinuousLinearMap.ext (fun u => ContinuousLinearMap.ext (fun v => (ha.metric u v).symm))
  · filter_upwards [h,hl] with a ha la
    apply ContinuousLinearMap.ext
    intro u
    change P.J a u = E a (Q.J (f a) (fderiv ℝ f a u))
    rw [ha.complex,la _]
  · filter_upwards [h,hl] with a ha la
    change P.R a = E a (Q.R (f a))
    rw [← ha.radial,la _]

theorem Laws.transfer (hq : Laws Q (f x) r) (hf : ContDiffAt ℝ ∞ f x)
    (he : ContDiffAt ℝ ∞ E x)
    (hl : ∀ᶠ a in 𝓝 x, Function.LeftInverse (E a) (fderiv ℝ f a))
    (hr : Function.RightInverse (E x) (fderiv ℝ f x))
    (h : ∀ᶠ a in 𝓝 x, Related P a Q (f a) (fderiv ℝ f a)) : Laws P x r := by
  obtain ⟨hg,hj,ha⟩ := smoothPull hq hf he hl h
  have t := h.self_of_nhds
  have hi := hl.self_of_nhds.injective
  refine ⟨hq.pos,hg,hj,ha,?_,?_,?_,?_,?_,?_⟩
  · intro u v
    rw [← t.metric,← t.metric v,hq.sym]
  · intro u hu
    rw [← t.metric]
    exact hq.positive _ (fun he => hu (hi (he.trans (map_zero _).symm)))
  · intro u
    apply hi
    rw [← t.complex,← t.complex,hq.sq,map_neg]
  · intro u v
    rw [← t.metric,← t.complex,← t.complex,hq.iso,t.metric]
  · rw [← t.metric,t.radial,hq.norm]
  obtain ⟨Γ,hΓ,hΩ,hR⟩ := hq.connection
  let D := fderiv ℝ f
  let B := fderiv ℝ D x
  let A := fun u v => E x (B u v + Γ (D x u) (D x v))
  have eq (u v : V) : D x (A u v) = B u v + Γ (D x u) (D x v) := hr _
  have df := (hf.differentiableAt (by simp)).hasFDerivAt
  have d : ContDiffAt ℝ ∞ D x := hf.fderiv_right (by simp)
  have dd : HasFDerivAt D B x := (d.differentiableAt (by simp)).hasFDerivAt
  have dc (v : V) := hasFDerivAt_const (𝕜:=ℝ) v x
  refine ⟨A,?_,?_,?_⟩
  · intro u v
    have e : B u v = B v u := hf.isSymmSndFDerivAt (by simp) u v
    unfold A
    rw [e,hΓ]
  · intro w u v
    have dp := ((hg.clm_comp hj).differentiableAt (by simp)).hasFDerivAt
    have dq := (hq.smooth.differentiableAt (by simp)).hasFDerivAt.comp x df
    have e : (fun a => Q.form (f a) (D a u) (D a v)) =ᶠ[𝓝 x] fun a => P.form a u v := by
      filter_upwards [h] with a ha using ha.form _ _
    have k := (((dq.clm_apply (dd.clm_apply (dc u))).clm_apply
      (dd.clm_apply (dc v))).congr_of_eventuallyEq e.symm).unique
        ((dp.clm_apply (dc u)).clm_apply (dc v))
    have l := congrArg (fun F : V →L[ℝ] ℝ => F w) k
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply,map_zero,zero_add,Function.comp_apply] at l
    change Q.form (f x) (D x u) (B w v) + (Q.form (f x) (B w u) (D x v) +
      fderiv ℝ Q.form (f x) (D x w) (D x u) (D x v)) = fderiv ℝ P.form x w u v at l
    rw [← l,hΩ,← t.form,← t.form u]
    change _ = Q.form (f x) (D x (A w u)) (D x v) + Q.form (f x) (D x u) (D x (A w v))
    rw [eq,eq,map_add,map_add,add_apply]
    abel
  · intro w
    have dr := (ha.differentiableAt (by simp)).hasFDerivAt
    have dq := (hq.smoothR.differentiableAt (by simp)).hasFDerivAt.comp x df
    have e : (fun a => D a (P.R a)) =ᶠ[𝓝 x] Q.R ∘ f := by
      filter_upwards [h] with a ha using ha.radial
    have k := ((dd.clm_apply dr).congr_of_eventuallyEq e.symm).unique dq
    have l : D x (fderiv ℝ P.R x w) + B w (P.R x) = fderiv ℝ Q.R (f x) (D x w) :=
      congrArg (fun F : V →L[ℝ] U => F w) k
    apply hi
    change D x _ = D x _
    rw [map_add,eq,← add_assoc,l,show D x (P.R x) = Q.R (f x) from t.radial,hR]

end Geo.Transport
#print axioms Geo.Transport.Laws.transfer

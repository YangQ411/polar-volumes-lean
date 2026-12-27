import Geo.ForwardEinstein
import Geo.ForwardReference
import Geo.Transport
import Geo.ForwardLink
import Geo.ForwardAction
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}

variable {k : ℕ}

open Geo.Transport P3A
variable (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

include h d in
theorem canonical (i : J) (p : R) (hp : p ∈ region (Vol.chart D i).target) :
    d.conn i p = levi (warped (g i)) p := by
  have hs := warp_metric h.metric i hp.1
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  apply hs.eq_of_pair
  intro w
  change G (g i) p _ w = G (g i) p _ w
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  exact (koszul (d.cone i) hp u v w).trans (koszul (warpedCone h.metric i) hp u v w).symm

include h in
theorem toTarget (i : J) (x : Domain) : x ∈ (Vol.chart D i).target := by
  exact ⟨trivial,h.metric.2.1 i _⟩

def shift (D : J → OpenPartialHomeomorph M Coord) (a : C(Reduction.T,C(M,M)))
    (i j : J) (t : Reduction.T) := Fwd.Warp.extend (inChart D a i j t)

include h d in
theorem shiftPull (i j : J) (t : Reduction.T) (p : R) (hp : 0 < p.1)
    (hy : a t ((Vol.chart D i).symm p.2) ∈ (D j).source) :
    Pull (warped (g i)) (warped (g j)) (shift D a i j t) p := by
  have hs : ContinuousAt (fun q : R => a t ((Vol.chart D i).symm q.2)) p :=
    (a t).continuous.continuousAt.comp (((Vol.chart D i).symm.continuousAt
      (toTarget h i p.2)).comp (continuousAt_snd (p:=p)))
  have hi : ∀ᶠ q in 𝓝 p, ∀ u v,
      warped (g j) (shift D a i j t q) (fderiv ℝ (shift D a i j t) q u)
        (fderiv ℝ (shift D a i j t) q v) = warped (g i) q u v := by
    filter_upwards [continuousAt_fst (Ioi_mem_nhds hp),hs ((D j).open_source.mem_nhds hy)] with q hq ht
    exact fun u v => ((d.action i j t q.2 (toTarget h _ _) ht _ hq).1 u v).symm
  refine ⟨warp_metric h.metric i hp,warp_metric h.metric j hp,?_,?_,hi⟩
  · exact contDiffAt_fst.prodMk ((actSmooth i h.torus j t hy).comp p contDiffAt_snd)
  · let F := (fderiv ℝ (shift D a i j t) p).toLinearMap
    have inj : Function.Injective F := by
      apply LinearMap.ker_eq_bot.mp
      refine eq_bot_iff.mpr fun x hx => ?_
      change fderiv ℝ (shift D a i j t) p x = 0 at hx
      change x = 0
      by_contra hn
      have pos := (warp_metric h.metric i hp).pos _ hn
      rw [← hi.self_of_nhds,hx,map_zero] at pos
      exact lt_irrefl _ pos
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) rfl).mp inj
    exact ⟨(LinearEquiv.ofBijective F ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

structure Transition (d : RealData D g ξ a) (i j : J) (t : Reduction.T) (p : R) : Prop where
  smooth : ContDiffAt ℝ ∞ (shift D a i j t) p
  invertible : (fderiv ℝ (shift D a i j t) p).IsInvertible
  tensor : Related (coneTensor (g i) (d.J i)) p (coneTensor (g j) (d.J j))
    (shift D a i j t p) (fderiv ℝ (shift D a i j t) p)
  connection : let F := shift D a i j t
    ∀ u v, fderiv ℝ F p (d.conn i p u v) =
      fderiv ℝ (fderiv ℝ F) p u v +
      d.conn j (F p) (fderiv ℝ F p u) (fderiv ℝ F p v)

include h d in
theorem transition (i j : J) (t : Reduction.T) (p : R) (hp : 0 < p.1)
    (hy : a t ((Vol.chart D i).symm p.2) ∈ (D j).source) :
    Transition d i j t p := by
  have hs := shiftPull h d i j t p hp hy
  have ha := d.action i j t _ (toTarget h i p.2) hy _ hp
  refine ⟨hs.smooth,hs.invert,⟨hs.isometry.self_of_nhds,fun u => (ha.2 u).symm,?_⟩,?_⟩
  · have hf := (actSmooth i h.torus j t hy).differentiableAt (by simp)
    have dr := (hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).prodMk
      (hf.hasFDerivAt.comp p (f:=Prod.snd) (hasFDerivAt_snd (𝕜:=ℝ) (p:=p)))
    change fderiv ℝ (shift D a i j t) p (radialMap p) = radialMap (shift D a i j t p)
    unfold shift Fwd.Warp.extend
    erw [dr.fderiv]
    simp [radialMap,rad]
  · dsimp only
    intro u v
    rw [canonical h d i p ⟨hp,toTarget h _ _⟩,
      canonical h d j (shift D a i j t p) ⟨hp,toTarget h _ _⟩]
    exact hs.conn u v

omit [MeasurableSpace M] [ChartedSpace Coord M] in
theorem dictionary (d : RealData D g ξ a) :
    (∀ i p, p ∈ region (Vol.chart D i).target → Fwd.Warp.RicciFlat (d.conn i) p) ↔
    (∀ i x, x ∈ (Vol.chart D i).target → Fwd.Warp.Einstein (g i) (d.conn i) x) := by
  constructor
  · exact fun hr i x hx => einstein (d.cone i) hx Fwd.Warp.dimension (hr i _ (within hx))
  · exact fun he i p hp => Einstein.reverse (d.cone i) hp (he i _ hp.2)


open P2T CategoryTheory

def homologyIso {N : Type} [TopologicalSpace N] (e : M ≃ₜ N) (n : ℕ) :
    H n M ≅ H n N where
  hom := push n (⟨e,e.continuous⟩ : C(M,N))
  inv := push n (⟨e.symm,e.symm.continuous⟩ : C(N,M))
  hom_inv_id := by
    rw [← compose, ← unitMap]
    exact congrArg (push n) (ContinuousMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := by
    rw [← compose, ← unitMap]
    exact congrArg (push n) (ContinuousMap.ext fun x => e.apply_symm_apply x)

omit [MeasurableSpace M] [ChartedSpace Coord M] in
theorem bettiTransport {N : Type} [TopologicalSpace N] (e : M ≃ₜ N) (k : ℕ) :
    P2Link.betti M k ↔ P2Link.betti N k := by
  let f := (homologyIso e 2).toLinearEquiv
  unfold P2Link.betti
  rw [f.finrank_eq]
  constructor
  · rintro ⟨h,d⟩
    exact ⟨Module.Finite.of_surjective f.toLinearMap f.surjective,d⟩
  · rintro ⟨h,d⟩
    exact ⟨Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective,d⟩

def CompatibleEinstein (k : ℕ) (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ξ : J → Domain → Domain) (η : J → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M) : Prop :=
  Link k D g ξ η a b ν ∧ ∃ d : RealData D g ξ a,
    ∀ i x, x ∈ (Vol.chart D i).target → Fwd.Warp.Einstein (g i) (d.conn i) x

theorem eligible_iff :
    Eligible k D g ξ η a b ν ↔ CompatibleEinstein k D g ξ η a b ν := by
  unfold Eligible CompatibleEinstein
  exact and_congr_right fun _ => exists_congr fun d => dictionary d

structure Description (h : Link k D g ξ η a b ν) (d : RealData D g ξ a) : Prop where
  ricci : ∀ i p, p ∈ region (Vol.chart D i).target → Fwd.Warp.RicciFlat (d.conn i) p
  einstein : ∀ i x, x ∈ (Vol.chart D i).target → Fwd.Warp.Einstein (g i) (d.conn i) x
  connection : ∀ i p, p ∈ region (Vol.chart D i).target → d.conn i p = levi (warped (g i)) p
  atlas : ∀ i j t (p : R), 0 < p.1 → a t ((Vol.chart D i).symm p.2) ∈ (D j).source →
    Transition d i j t p
  reeb : ∀ i p, p ∈ region (Vol.chart D i).target →
      d.J i p (radialMap p) = hor (ξ i p.2)
  periods : ∀ u : E 3, ∀ t, (∀ p, a (radiansEquiv.symm (P2B.orbit u t)) p = p) ↔
    ∀ i, ∃ k : ℤ, t * u i = 2 * π * k
  levelAction : let _ := h.action
    ContinuousSMul P2B.T M ∧ FaithfulSMul P2B.T M
  coneAction : let _ := h.coneAction
    ContinuousSMul P2B.T (ℝ × M) ∧ FaithfulSMul P2B.T (ℝ × M)
  mass : Vol.Laws D g ν ∧ ∀ t, Measure.map (a t) ν = ν
  topology : ∀ {N : Type} [TopologicalSpace N], (M ≃ₜ N) → P2Link.betti N k
  charts : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (ℝ × M)]
      (fw : ∀ i, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ × Domain) ∞ (A D i) (A D i).source)
      (bw : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ × Domain) 𝓘(ℝ,V) ∞ (A D i).symm (A D i).target),
    let _ := h.coneAction
    Joint (ℝ × M) V ∧ ∀ p, (h.ref d fw bw).moment p =
      Real.exp p.1 ^ 2 • (h.ref d fw bw).moment (0,p.2)

theorem describe (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
    (hr : ∀ i p, p ∈ region (Vol.chart D i).target → Fwd.Warp.RicciFlat (d.conn i) p) :
    Description h d := by
  refine ⟨hr,(dictionary d).mp hr,canonical h d,transition h d,?_,?_,
    ⟨h.continuous,h.faithful⟩,⟨h.coneContinuous,h.coneFaithful⟩,h.laws,
    fun e => (bettiTransport e k).mp h.betti,?_⟩
  · intro i p hp
    rw [radialReeb (d.cone i) (d.parallel i) hp,d.xi i _ hp.2]
  · intro u t
    rw [symm_orbit,h.torus.2.2.2.2.1]
    rfl
  · intro V _ _ _ fw bw
    exact ⟨h.realAction fw bw,h.homogeneous d fw bw⟩

end Geo.Forward
namespace Geo
open Forward PolarVolumes PolarVolumes.Analytic LinkIntegral
open PolarVolumes.Reduction.Patch (Coord)
open MeasureTheory
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}

/-- D1. The real cone/Einstein dictionary, preserving the supplied tuple. -/
theorem domain :
    (Eligible k D g ξ η a b ν ↔ CompatibleEinstein k D g ξ η a b ν) ∧
    ∀ q : Eligible k D g ξ η a b ν, ∃ d : Transport.RealData D g ξ a, Description q.1 d := by
  refine ⟨eligible_iff,?_⟩
  intro q
  obtain ⟨d,hd⟩ := q.2
  exact ⟨d,describe q.1 d hd⟩
end Geo
#print axioms Geo.domain
#check Geo.domain


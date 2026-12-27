import Extremal.TraceLocal
noncomputable section
namespace Extremal
open Geo Geo.Transport Geo.Forward P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter P3A
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


def hConn (d : RealData D g ξ a) (i : J) (x v : Domain) : Domain →L[ℝ] Domain :=
  (ContinuousLinearMap.snd ℝ ℝ Domain).comp
    ((d.conn i (1,x) (0,v)).comp (ContinuousLinearMap.inr ℝ ℝ Domain))

include h in
theorem hCompat (i : J) (x v w z : Domain) :
    fderiv ℝ (fun y => g i y w z) x v =
        g i x (hConn d i x v w) z + g i x w (hConn d i x v z) := by
  have hp : leaf x ∈ region (Vol.chart D i).target := within (toTarget h i x)
  have e := (d.cone i).compatible _ hp (hor v) (hor w) (hor z)
  rw [dG_eq (d.cone i) hp] at e
  simp [dG,G,leaf,hor] at e
  exact e

theorem negJ_radial (i : J) (x : Domain) (u : E 3) {t : ℝ} (ht : 0 < t) :
    (negJ h d i u (t,x)).1 = t * (2 * h.μ d (0,(Vol.chart D i).symm x) u) := by
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ R
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  let e := q.w i
  let z : R := (t,x)
  let p := e.c.symm z
  have hz : z ∈ e.c.target := ⟨ht,toTarget h i x⟩
  have hp : p ∈ e.c.source := e.c.map_target hz
  have he : e.c p = z := e.c.right_inv hz
  have h₁ : q.moment p u = (1/2:ℝ) * (q.P i).form z ((q.P i).R z) (e.speed z u) := by
    have h' := q.change e hp i hp
    rw [q.evaluate e hp,← h'.form,h'.radial,e.sendD e hp hp q.joint,he]
  have h₂ : q.moment p = t^2 • h.μ d (0,(Vol.chart D i).symm x) := by
    have h' := h.homogeneous d (h.fw L) (h.bw L) p
    change q.moment p = Real.exp (Real.log t) ^ 2 • h.μ d (0,(Vol.chart D i).symm x) at h'
    rwa [Real.exp_log ht] at h'
  have hc : G (g i) z (radialMap z) (negJ h d i u z) =
      (q.P i).form z ((q.P i).R z) (e.speed z u) := by
    have hh := (d.parallel i).orth z hz (radialMap z) (negJ h d i u z)
    rw [← hh]
    change G (g i) z (d.J i z (radialMap z)) (d.J i z (-(d.J i z (e.speed z u)))) = _
    rw [map_neg,(d.parallel i).sq z hz,neg_neg]
    rfl
  rw [← hc,h₂,smul_apply,smul_eq_mul] at h₁
  have hs : t^2 * h.μ d (0,(Vol.chart D i).symm x) u =
      (1/2:ℝ) * (t * (negJ h d i u (t,x)).1) := by
    simpa [G,radialMap,z,rad] using h₁
  apply mul_left_cancel₀ ht.ne'
  linarith only [hs]

private theorem fullTrace (K : R →ₗ[ℝ] R) :
    LinearMap.trace ℝ R K = (K rad).1 + LinearMap.trace ℝ Domain (block K) := by
  let a := (LinearMap.fst ℝ ℝ Domain).comp K
  let b := (LinearMap.snd ℝ ℝ Domain).comp K
  let inc := LinearMap.inr ℝ ℝ Domain
  have e : K = a.smulRight rad + inc.comp b := by
    apply LinearMap.ext
    intro u
    simp [a,b,inc,rad]
  conv_lhs => rw [e,map_add,LinearMap.trace_smulRight,LinearMap.trace_comp_comm']
  rfl

theorem horizontal (i : J) (x : Domain) (u : E 3) :
    div (d.conn i) (negJ h d i u) (1,x) =
      6 * (2 * h.μ d (0,(Vol.chart D i).symm x) u) +
      LinearMap.trace ℝ Domain (fderiv ℝ (fun z => (negJ h d i u (1,z)).2) x).toLinearMap +
      LinearMap.trace ℝ Domain (hConn d i x (negJ h d i u (1,x)).2).toLinearMap := by
  let Y := negJ h d i u
  let c := 2 * h.μ d (0,(Vol.chart D i).symm x) u
  let p : R := (1,x)
  have hp : p ∈ region (Vol.chart D i).target := within (toTarget h i x)
  have dy : HasFDerivAt Y (fderiv ℝ Y p) p :=
    ((negJ_smooth h d hp u).differentiableAt (by simp)).hasFDerivAt
  have h₁ : (Y p).1 = c := by simpa [p,Y,c] using negJ_radial h d i x u one_pos
  have h₂ : (fderiv ℝ Y p rad).1 = c := by
    have dr : HasDerivAt (fun t => (t,x)) (rad : R) 1 :=
      (hasDerivAt_id' (1:ℝ)).prodMk (hasDerivAt_const 1 x)
    have dt := ((ContinuousLinearMap.fst ℝ ℝ Domain).hasFDerivAt.comp_hasDerivAt (1:ℝ)
      (dy.comp_hasDerivAt (1:ℝ) dr))
    have eq : (fun t => t*c) =ᶠ[𝓝 (1:ℝ)] ((ContinuousLinearMap.fst ℝ ℝ Domain) ∘
        (Y ∘ fun t => (t,x))) := by
      filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by exact one_pos)] with t ht
      exact (negJ_radial h d i x u ht).symm
    have a := (dt.congr_of_eventuallyEq eq).unique ((hasDerivAt_id' (1:ℝ)).mul_const c)
    rwa [one_mul] at a
  have h₃ : (nab (d.conn i) Y p rad).1 = c := by
    simp only [nab,add_apply,Prod.fst_add,h₂,(d.cone i).torsion p hp (Y p) rad,
      radial (d.cone i) hp,add_zero]
  have h₄ : block (nab (d.conn i) Y p).toLinearMap =
      c • (LinearMap.id : Domain →ₗ[ℝ] Domain) +
      (fderiv ℝ (fun z => (Y (1,z)).2) x).toLinearMap +
      (hConn d i x (Y p).2).toLinearMap := by
    have di := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
    have dt := (ContinuousLinearMap.snd ℝ ℝ Domain).hasFDerivAt.comp x (dy.comp x di)
    have de : Y p = c • rad + hor (Y p).2 := by rw [← h₁]; simp [rad,hor]
    refine LinearMap.ext fun w => ?_
    change (fderiv ℝ Y p (hor w) + d.conn i p (Y p) (hor w)).2 =
      c • w + fderiv ℝ (fun z => (Y (1,z)).2) x w + (d.conn i p (hor (Y p).2) (hor w)).2
    erw [dt.fderiv]
    rw [de,map_add,map_smul,add_apply,smul_apply,mixed (d.cone i) hp]
    simp [rad,hor,p,add_assoc,add_comm,add_left_comm]
  change LinearMap.trace ℝ R (nab (d.conn i) Y p).toLinearMap =
    6 * c + LinearMap.trace ℝ Domain (fderiv ℝ (fun z => (Y (1,z)).2) x).toLinearMap +
      LinearMap.trace ℝ Domain (hConn d i x (Y p).2).toLinearMap
  change ((nab (d.conn i) Y p).toLinearMap rad).1 = c at h₃
  rw [fullTrace,h₃,h₄,map_add,map_add,map_smul,LinearMap.trace_id,Fwd.Warp.dimension]
  norm_num
  ring

end Extremal
#print axioms Extremal.horizontal

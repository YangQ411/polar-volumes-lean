import Geo.ForwardReal
import Geo.TransportData
import Geo.ForwardEligible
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
namespace Link
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (ℝ × M)]
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
  (fw : ∀ i, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ × Domain) ∞ (A D i) (A D i).source)
  (bw : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ × Domain) 𝓘(ℝ,V) ∞ (A D i).symm (A D i).target)

def win (i : J) : Window V (ℝ × M) (ℝ × Domain) := ⟨A D i,fw i,bw i⟩

theorem rad_zero : radians 0 = 0 := by
  rw [← symm_expV,P3A.expV_zero,symm_one]

include h d in
theorem coordinateReeb (i : J) (p : ℝ × M) (hp : p ∈ (A D i).source) :
    let _ := h.coneAction
    (win fw bw i).speed (A D i p) b =
      (d.J i (A D i p)) (radialMap (A D i p)) := by
  let _ := h.coneAction
  have hi : p.2 ∈ (D i).source := by
    have h' : p.2 ∈ (Vol.chart D i).source := hp.2
    simpa using h'
  have hv := (win fw bw i).velocity (p:=p) hp (h.realAction fw bw) b
  have ht := h.torus.2.2.2.2.2.1 i p.2 0 (by rw [zero_smul,rad_zero,h.torus.2.2.1]; exact hi)
  dsimp only at ht
  rw [zero_smul,rad_zero,h.torus.2.2.1] at ht
  have hh : (A D i p) ∈ region (Vol.chart D i).target :=
    ⟨Real.exp_pos p.1,(Vol.chart D i).map_source hp.2⟩
  have he := radialReeb (d.cone i) (d.parallel i) hh
  rw [d.xi i _ hh.2] at he
  dsimp only
  rw [he]
  apply hv.unique
  have eq : (fun t => (win fw bw i).c (P2B.orbit b t • p)) =
      fun t => (Real.exp p.1,modelEquiv (D i (a (radians (t • b)) p.2))) := by
    funext t
    rw [h.cone_smul,symm_orbit]
    rfl
  rw [eq]
  exact (hasDerivAt_const (0:ℝ) (Real.exp p.1)).prodMk ht

include h d in
theorem coordinateRelated (i j : J) (t : P2B.T) (p : ℝ × M) (hp : p ∈ (A D i).source) :
    let _ := h.coneAction
    t • p ∈ (A D j).source →
    Related (coneTensor (g i) (d.J i)) (A D i p)
      (coneTensor (g j) (d.J j)) (A D j (t • p)) ((win fw bw i).push (win fw bw j) t p) := by
  let _ := h.coneAction
  dsimp only
  intro ht
  let s := radiansEquiv.symm t
  let S := inChart D a i j s
  let x := Vol.chart D i p.2
  have hx : x ∈ (Vol.chart D i).target := (Vol.chart D i).map_source hp.2
  have he : (Vol.chart D i).symm x = p.2 := (Vol.chart D i).left_inv hp.2
  have hy : a s ((Vol.chart D i).symm x) ∈ (D j).source := by
    rw [he,← Vol.source]
    exact ht.2
  have h₁ := d.action i j s x hx hy _ (Real.exp_pos p.1)
  have eq : A D j (t • p) = (Real.exp p.1,S x) := by
    change (Real.exp p.1,Vol.chart D j (a s p.2)) =
      (Real.exp p.1,Vol.chart D j (a s ((Vol.chart D i).symm x)))
    rw [he]
  have h₂ : (win fw bw i).push (win fw bw j) t p =
      fderiv ℝ (extend S) (Real.exp p.1,x) := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [continuousAt_fst (Ioi_mem_nhds (Real.exp_pos p.1))] with y hy'
    exact Prod.ext (Real.exp_log hy') rfl
  rw [h₂,eq]
  refine ⟨fun u v => (h₁.1 u v).symm,fun u => (h₁.2 u).symm,?_⟩
  have hs : DifferentiableAt ℝ S x := (actSmooth i h.torus j s hy).differentiableAt (by simp)
  have dr := (hasFDerivAt_fst (𝕜:=ℝ) (p:=(Real.exp p.1,x))).prodMk
    (hs.hasFDerivAt.comp (Real.exp p.1,x) (f := Prod.snd) (hasFDerivAt_snd (𝕜:=ℝ) (p:=(Real.exp p.1,x))))
  change fderiv ℝ (extend S) _ (radialMap (Real.exp p.1,x)) = radialMap (Real.exp p.1,S x)
  unfold Fwd.Warp.extend
  erw [dr.fderiv]
  simp [radialMap,rad]

def ref (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)
    (fw : ∀ i, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ × Domain) ∞ (A D i) (A D i).source)
    (bw : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ × Domain) 𝓘(ℝ,V) ∞ (A D i).symm (A D i).target) :
    let _ := h.coneAction
    Reference V (ℝ × M) J (ℝ × Domain) b (fun x => Real.exp x.1) := by
  let _ := h.coneAction
  exact {
    joint := h.realAction fw bw
    w := win fw bw
    idx := fun x => h.idx x.2
    mem := h.idx_cone
    P := fun i => coneTensor (g i) (d.J i)
    laws := fun i p hp => coneLaws (d.cone i) (d.parallel i)
      (p:=A D i p) ⟨Real.exp_pos p.1,(Vol.chart D i).map_source hp.2⟩
    preserve := fun i j t p hp ht => h.coordinateRelated d fw bw i j t p hp ht
    reeb := fun i p hp => h.coordinateReeb d fw bw i p hp }


include h d in
theorem homogeneous (p : ℝ × M) :
    let _ := h.coneAction
    (h.ref d fw bw).moment p = (Real.exp p.1)^2 • (h.ref d fw bw).moment (0,p.2) := by
  let _ := h.coneAction
  dsimp only
  let i := h.idx p.2
  let q : ℝ × M := (0,p.2)
  let e := win fw bw i
  have hp : p ∈ e.c.source := h.idx_cone p
  have hq : q ∈ e.c.source := h.idx_cone q
  ext u
  have hs : (e.speed (e.c p) u).2 = (e.speed (e.c q) u).2 := by
    have hv := (e.velocity hp (h.realAction fw bw) u).snd
    have hv' := (e.velocity hq (h.realAction fw bw) u).snd
    have eq := HasFDerivAt.unique hv hv'
    simpa using congrArg (fun c : ℝ →L[ℝ] Domain => c 1) eq
  have hr : ∀ y ∈ e.c.source, d.J i (e.c y) (radialMap (e.c y)) = hor (ξ i (e.c y).2) := by
    intro y hy
    have hh : e.c y ∈ region (Vol.chart D i).target :=
      ⟨Real.exp_pos y.1,(Vol.chart D i).map_source hy.2⟩
    rw [radialReeb (d.cone i) (d.parallel i) hh,d.xi i _ hh.2]
  change (1/2:ℝ) * G (g i) (e.c p) (d.J i (e.c p) (radialMap (e.c p))) (e.speed (e.c p) u) =
    (Real.exp p.1)^2 * ((1/2:ℝ) * G (g i) (e.c q) (d.J i (e.c q) (radialMap (e.c q))) (e.speed (e.c q) u))
  rw [hr p hp,hr q hq,G,G,hs]
  rw [show (e.c p).1 = Real.exp p.1 from rfl,show (e.c q).1 = Real.exp 0 from rfl,
    show (e.c q).2 = (e.c p).2 from rfl]
  simp only [hor,zero_mul,zero_add,Real.exp_zero,one_pow,one_mul]
  ring

end Link
end Geo.Forward
#print axioms Geo.Forward.Link.ref
#print axioms Geo.Forward.Link.homogeneous


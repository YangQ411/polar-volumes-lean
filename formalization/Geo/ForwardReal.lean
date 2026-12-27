import Geo.ForwardParallel
import Geo.ForwardLink
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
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

open Levi Levi.Kaehler
open scoped ComplexOrder
variable {M K Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    {D : K → OpenPartialHomeomorph M Coord}
    {g : K → P2Q.Field} {ξ : K → Domain → Domain}
    {a : C(Reduction.T,C(M,M))}
    {E : (Ioi (0:ℝ) × M) ≃ₜ Y}
    {B : K → OpenPartialHomeomorph Y W}
    {f : K → W → ℝ} {A₀ : K → W → W}
    {L : K → ℝ × Domain → W} {l : K → Domain → W}
    (hm : ChartMetric D g) (hc : Fwd.ConeCharts D g ξ a E B f A₀ L l)
    (i : K) {p : R}

def lift (E : (Ioi (0:ℝ) × M) ≃ₜ Y) (B : K → OpenPartialHomeomorph Y W)
    (a : C(Reduction.T,C(M,M))) (t : Reduction.T) (i j : K) (z : W) : W :=
  let q := E.symm ((B i).symm z)
  B j (E (q.1,a t q.2))

include hc in
theorem liftAnalytic (j : K) (t : Reduction.T) (z : W) (hz : z ∈ (B i).target)
    (hy : E ((E.symm ((B i).symm z)).1,a t (E.symm ((B i).symm z)).2) ∈ (B j).source) :
    AnalyticAt ℂ (lift E B a t i j) z := by
  obtain ⟨k,F,hF,hk,he⟩ := hc.2.2.2.2.2 t i z hz
  have hm : F z ∈ ((B k).symm.trans (B j)).source :=
    ⟨hk,by change (B k).symm (F z) ∈ (B j).source; rw [he.self_of_nhds]; exact hy⟩
  have ha := (hc.2.1 k j _ hm).1.comp hF
  exact ha.congr (he.mono fun w hw => congrArg (B j) hw)

include hc in
theorem liftValue (t : Reduction.T) (hp : 0 < p.1) :
    E ((E.symm ((B i).symm (L i p))).1,a t (E.symm ((B i).symm (L i p))).2) =
      E (⟨p.1,hp⟩,a t ((Vol.chart D i).symm p.2)) := by
  have e := (hc.2.2.2.1 i _ hp p.2).2.2.1 hp
  rw [e,E.symm_apply_apply]
  rfl

include hc in
theorem liftActual (j : K) (t : Reduction.T) (hp : 0 < p.1)
    (hy : a t ((Vol.chart D i).symm p.2) ∈ (D j).source) :
    E ((E.symm ((B i).symm (L i p))).1,a t (E.symm ((B i).symm (L i p))).2) =
      (B j).symm (L j (extend (inChart D a i j t) p)) := by
  rw [liftValue hc i t hp]
  have e := (hc.2.2.2.1 j _ hp (inChart D a i j t p.2)).2.2.1 hp
  rw [show extend (inChart D a i j t) p = (p.1,inChart D a i j t p.2) from rfl,e]
  simp only [inChart,ContinuousLinearEquiv.symm_apply_apply,(D j).left_inv
    (show a t ((D i).symm (modelEquiv.symm p.2)) ∈ (D j).source from hy)]
  rfl

variable {η : K → P2Q.Form} {b : ConeHessian.Space}
  (ht : ChartTorus D g ξ η a b)

include ht in
theorem actSmooth (j : K) (t : Reduction.T) {x : Domain}
    (hy : a t ((Vol.chart D i).symm x) ∈ (D j).source) :
    ContDiffAt ℝ ∞ (inChart D a i j t) x := by
  obtain ⟨s,rfl⟩ := ht.2.2.2.1 t
  exact ((ht.2.2.2.2.2.2 i j).1 s x hy).comp x
    (show ContDiffAt ℝ ∞ (fun y => (s,y)) x from contDiffAt_const.prodMk contDiffAt_id)

include hc ht in
theorem liftDeriv (j : K) (t : Reduction.T) (hp : 0 < p.1)
    (hx : p.2 ∈ (Vol.chart D i).target)
    (hy : a t ((Vol.chart D i).symm p.2) ∈ (D j).source) :
    let F := lift E B a t i j
    let R₀ := extend (inChart D a i j t)
    AnalyticAt ℂ F (L i p) ∧ ∀ u,
      fderiv ℝ F (L i p) (fderiv ℝ (L i) p u) =
        fderiv ℝ (L j) (R₀ p) (fderiv ℝ R₀ p u) := by
  intro F R₀
  have h₁ := hc.2.2.2.1 i _ hp p.2
  have h₂ := hc.2.2.2.1 j _ hp (R₀ p).2
  have hA : AnalyticAt ℂ F (L i p) :=
    liftAnalytic hc i j t _ h₁.2.1 (by rw [liftActual hc i j t hp hy]; exact (B j).map_target h₂.2.1)
  have hc0 := ((Vol.chart D i).symm.continuousAt hx).comp
    (continuousAt_snd (p:=p))
  have hcont : ContinuousAt (fun q : R => a t ((Vol.chart D i).symm q.2)) p :=
    (a t).continuous.continuousAt.comp hc0
  have he : F ∘ L i =ᶠ[𝓝 p] L j ∘ R₀ := by
    filter_upwards [continuousAt_fst (Ioi_mem_nhds hp),hcont ((D j).open_source.mem_nhds hy)] with q hq hyq
    simp only [F,Function.comp_apply,lift]
    rw [liftActual hc i j t hq hyq]
    exact (B j).right_inv (hc.2.2.2.1 j _ hq (R₀ q).2).2.1
  have hd : DifferentiableAt ℝ R₀ p := differentiableAt_fst.prodMk
    (((actSmooth i ht j t hy).differentiableAt (by simp)).comp p differentiableAt_snd)
  have e : fderiv ℝ (F ∘ L i) p = fderiv ℝ (L j ∘ R₀) p := he.fderiv_eq
  rw [fderiv_comp _ (hA.differentiableAt.restrictScalars ℝ) (h₁.1.differentiableAt (by simp)),
    fderiv_comp (f:=R₀) p (h₂.1.differentiableAt (by simp)) hd] at e
  exact ⟨hA,fun u => congrArg (fun T : R →L[ℝ] W => T u) e⟩

include hm hc ht in
theorem realPreserves (j : K) (t : Reduction.T) {x : Domain}
    (hx : x ∈ (Vol.chart D i).target)
    (hy : a t ((Vol.chart D i).symm x) ∈ (D j).source) :
    PreservesAt (g i) (g j) (pulledJ (L i)) (pulledJ (L j)) (inChart D a i j t) x := by
  intro r hr
  let p := (r,x)
  let S := inChart D a i j t
  let R₀ := extend S
  let F := lift E B a t i j
  have hs : DifferentiableAt ℝ S x := (actSmooth i ht j t hy).differentiableAt (by simp)
  have he (u) : fderiv ℝ R₀ p u = (u.1,fderiv ℝ S x u.2) := by
    have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      (hs.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜:=ℝ) (p:=p)))
    exact congrArg (fun l : R →L[ℝ] R => l u) d.fderiv
  constructor
  · intro u v
    change G _ _ _ _ = G _ _ (fderiv ℝ R₀ p u) (fderiv ℝ R₀ p v)
    rw [he,he,G,G,((ht.2.2.2.2.2.2 i j).2 t x hy).1]
  intro u
  have h₁ := normalPull hm hc i (p:=p) hr
  have h₂ := normalPull hm hc j (p:=R₀ p) hr
  obtain ⟨ha,hd⟩ := liftDeriv hc i ht j t (p:=p) hr hx hy
  have hinj : Function.Injective (fderiv ℝ (L j) (R₀ p)) := by
    obtain ⟨e,he⟩ := h₂.invert
    rw [← he]
    exact e.injective
  apply hinj
  have hj (v) : fderiv ℝ F (L i p) (Complex.I • v) = Complex.I • fderiv ℝ F (L i p) v := by
    rw [ha.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ F (L i p)) _ _
  change fderiv ℝ (L j) (R₀ p) (fderiv ℝ R₀ p (pulledJ (L i) p u)) =
    fderiv ℝ (L j) (R₀ p) (pulledJ (L j) (R₀ p) (fderiv ℝ R₀ p u))
  rw [pushedJ h₂.invert,← hd,← hd,pushedJ h₁.invert,hj]

def realData (hm : ChartMetric D g) (hc : Fwd.ConeCharts D g ξ a E B f A₀ L l)
    (ht : ChartTorus D g ξ η a b) : Geo.Transport.RealData D g ξ a where
  conn i := levi (warped (g i))
  J i := pulledJ (L i)
  cone i := warpedCone hm i
  parallel i := parallel hm hc i
  xi i x _ := xiAtOne hm hc i x
  action i j t _ := realPreserves hm hc i ht j t

end Geo.Forward
#print axioms Geo.Forward.realData


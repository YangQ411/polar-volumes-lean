import Geo.ForwardPull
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

theorem normalSmooth {f : W → ℝ} {z : W} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (normalizedMetric f) z := by
  have h₂ := (h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  apply smoothCLM
  intro u
  apply smoothCLM
  intro v
  simp only [metric_apply,Levi.L,Levi.H]
  have h₃ (u v : W) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ f) x u v) z :=
    (h₂.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (((h₃ _ _).add (h₃ _ _)).div_const _)

include hc in
theorem matrixPos {z : W} (hz : z ∈ (B i).target) :
    (matrix (f i) z).PosDef := by
  obtain ⟨h,_,hp,_⟩ := hc.2.2.1 i z hz
  apply PolarVolumes.Analytic.Patch.matrix_pos (h.of_le (by simp))
  intro u hu
  have e := hp u hu
  rw [metric_apply] at e
  linarith

include hc in
theorem normalMetric {z : W} (hz : z ∈ (B i).target) :
    MetricAt (normalizedMetric (f i)) z := by
  obtain ⟨h,_,hp,_⟩ := hc.2.2.1 i z hz
  refine ⟨normalSmooth h,?_,hp⟩
  filter_upwards [(B i).open_target.mem_nhds hz] with t ht
  exact metric_symm ((hc.2.2.1 i _ ht).1.of_le (by simp))

include hc in
theorem normalConn {z : W} (hz : z ∈ (B i).target) (u v : W) :
    levi (normalizedMetric (f i)) z u v = Christoffel (matrix (f i)) z u v := by
  have q := normalMetric hc i hz
  apply q.eq_of_pair
  intro w
  have h := (hc.2.2.1 i z hz).2.2.2.2.1.2.1 u v w
  have d := q.smooth.differentiableAt (by simp)
  rw [dmetric d,dmetric d,dmetric d] at h
  rw [pairLevi q.pos,← h]
  ring

include hm hc in
theorem normalPull (hp : 0 < p.1) :
    Pull (warped (g i)) (normalizedMetric (f i)) (L i) p := by
  have h := hc.2.2.2.1 i _ hp p.2
  have eq : ∀ᶠ q in 𝓝 p, ∀ u v : R,
      normalizedMetric (f i) (L i q) (fderiv ℝ (L i) q u) (fderiv ℝ (L i) q v) =
      warped (g i) q u v := by
    filter_upwards [continuousAt_fst (Ioi_mem_nhds hp)] with q hq
    exact fun u v => (hc.2.2.2.1 i _ hq q.2).2.2.2 _ _ _ _
  refine ⟨warp_metric hm i hp,normalMetric hc i h.2.1,h.1,?_,eq⟩
  have hd : Module.finrank ℝ R = Module.finrank ℝ W := by
    simp [R,W,Module.finrank_prod,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  let F := (fderiv ℝ (L i) p).toLinearMap
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx => ?_
    change fderiv ℝ (L i) p x = 0 at hx
    change x = 0
    by_contra hn
    have pos := (warp_metric hm i hp).pos _ hn
    rw [← eq.self_of_nhds,hx,map_zero] at pos
    exact lt_irrefl _ pos
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) hd).mp inj
  exact ⟨(LinearEquiv.ofBijective F ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

include hm hc in
theorem normalTransport (hp : 0 < p.1) (u v : R) :
    fderiv ℝ (L i) p (levi (warped (g i)) p u v) =
      fderiv ℝ (fderiv ℝ (L i)) p u v +
      Christoffel (matrix (f i)) (L i p) (fderiv ℝ (L i) p u) (fderiv ℝ (L i) p v) := by
  rw [(normalPull hm hc i hp).conn,normalConn hc i (hc.2.2.2.1 i _ hp p.2).2.1]
end Geo.Forward
#print axioms Geo.Forward.normalTransport


import Results.EBanachNormalize
import Results.EEllipticReady
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

open FluxJet (ChartSmooth)

include hv dk hd H ha hl in
theorem spatial_chart (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hL : GeometricOperator v F z k α L) (hQ : GeometricPolynomial v F z k L Q)
    (g : A.ZeroSpace α) (hg : ChartSmooth g) (i : I) :
    ∀ᶠ u in 𝓝 (0:A.TwoSpace α), ∀ r ε d,
      (∀ q ∈ body v z, 1 + descend (L u + Q u u) q =
        Real.exp (d - r * jetValue u q - ε * descend g q)) →
      ContDiffOn ℝ ∞ (jetValue u ∘ A.proj i) (A.U i) := by
  obtain ⟨s,hs,a,hu,hp⟩ := H.1 i
  obtain ⟨δ,hδ,h⟩ := fixed_coefficients hv k dk hd H U hU i a hu g hg
  filter_upwards [Metric.ball_mem_nhds (0:A.TwoSpace α) hδ] with u hsmall r ε d he x hx
  rw [Metric.mem_ball,dist_zero_right] at hsmall
  have hn : ‖chartEntries (jetValue u ∘ A.proj i) x‖ < δ :=
    (chart_bound u i x hx).trans_lt hsmall
  have ht := h x hx _ hn r ε d
  apply ContDiffAt.contDiffWithinAt
  refine chart_regular u ha hl i hx (localPDE (blockAt a F k) (descend g ∘ A.proj i) r ε d)
    ht.1 ht.2 ?_
  filter_upwards [(A.op i).mem_nhds hx] with y hy
  exact chart_equation hv k dk hd H ha U hU L Q hL hQ u g r ε d he i a hs hu hp y hy

include hv dk hd H ha hl in
theorem spatial_regular (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hL : GeometricOperator v F z k α L) (hQ : GeometricPolynomial v F z k L Q)
    (n : A.TwoSpace α →L[ℝ] ℝ) (a g : A.ZeroSpace α)
    (h1 : ∀ w, a.val.val.1 w = 1) (hg : ChartSmooth g) (r s : ℝ) :
    ∀ᶠ u in 𝓝 (0:A.TwoSpace α), ∀ ε d,
      pathResidual (ratioLog L Q) (A.inclusion α) n a g r s (ε,u,d) = 0 →
      ∀ i, ContDiffOn ℝ ∞ (jetValue u ∘ A.proj i) (A.U i) := by
  have hs := eventually_all.mpr (spatial_chart hv k dk hd H ha hl U hU L Q hL hQ g hg)
  filter_upwards [hs,exp_equation H L Q n a g h1 r s] with u hu hw ε d he i
  exact hu i (r+s*ε) ε d (hw ε d he)

#print axioms spatial_regular
end PolarVolumes.LocalLift

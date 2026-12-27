import Results.EGeoChartP
import Results.EPathRecover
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

open FluxJet

def sourceTerm (g : Z4 → ℝ) (r ε d : ℝ) (p : Z4 × ChartJet) :=
  Real.exp (d - r * p.2.1 - ε * g p.1)

def localPDE (C : ChartBlock) (g : Z4 → ℝ) (r ε d : ℝ) (p : Z4 × ChartJet) :=
  1 + chartP C p - sourceTerm g r ε d p

theorem source_smooth (g : Z4 → ℝ) (r ε d : ℝ) (p : Z4 × ChartJet)
    (hg : ContDiffAt ℝ ∞ g p.1) :
    ContDiffAt ℝ ∞ (sourceTerm g r ε d) p := by
  have h : ContDiffAt ℝ ∞ (fun y : Z4 × ChartJet => y.2.1) p := by fun_prop
  exact ((contDiffAt_const.sub (contDiffAt_const.mul h)).sub
    (contDiffAt_const.mul (hg.comp p contDiffAt_fst))).exp

include H in
theorem exp_equation (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (n : A.TwoSpace α →L[ℝ] ℝ) (a g : A.ZeroSpace α)
    (h1 : ∀ w, a.val.val.1 w = 1) (r s : ℝ) :
    ∀ᶠ u in 𝓝 (0:A.TwoSpace α), ∀ ε d,
      pathResidual (ratioLog L Q) (A.inclusion α) n a g r s (ε,u,d) = 0 →
      ∀ q ∈ body v z, 1 + descend (L u + Q u u) q =
        Real.exp (d - (r + s*ε)*jetValue u q - ε * descend g q) := by
  filter_upwards [OpenPath.smooth_log L Q] with u hu ε d he q hq
  have ht := residual_value H (ratioLog L Q) n a g h1 r s ε u d hq
  rw [he] at ht
  rw [← H.2] at hq
  obtain ⟨w,rfl⟩ := hq
  have hx : descend (0 : A.ZeroSpace α) (A.point w) = 0 := by rw [descend_site]; rfl
  change descend (0:A.ZeroSpace α) _ = _ at ht
  rw [hx,descend_site] at ht
  rw [descend_site]
  have hl : val (ratioLog L Q u) w = d - (r + s*ε)*jetValue u (A.point w) -
      ε * descend g (A.point w) := by
    unfold val
    linarith
  rw [← hl]
  change 1 + val (L u + Q u u) w = Real.exp (val (logOne (L u + Q u u)) w)
  rw [(hu.2 w).2,Real.exp_log (hu.2 w).1]

include hv dk hd H ha in
theorem chart_equation
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hL : GeometricOperator v F z k α L) (hQ : GeometricPolynomial v F z k L Q)
    (u : A.TwoSpace α) (g : A.ZeroSpace α) (r ε d : ℝ)
    (he : ∀ q ∈ body v z, 1 + descend (L u + Q u u) q =
      Real.exp (d - r * jetValue u q - ε * descend g q))
    (i : I) {s : Set Plane} (a : LiftDomain v z s) (hs : IsOpen s)
    (hu : A.U i = domain a.T a.q₀ s) (hp : A.proj i = liftPoint a.T a.q₀)
    (x : Z4) (hx : x ∈ A.U i) :
    localPDE (blockAt a F k) (descend g ∘ A.proj i) r ε d
      (x,chartEntries (jetValue u ∘ A.proj i) x) = 0 := by
  have hx' : x ∈ domain a.T a.q₀ s := hu ▸ hx
  have hq : A.proj i x ∈ body v z := H.2 ▸ (mem_range_self (f:=A.point) ⟨i,x,hx⟩)
  have ht := he _ hq
  rw [descend_add,hL u i a hs hu hp x hx] at ht
  have hq' := quad_chart hv dk hd U hU H ha u (Q u u)
    (fun y hy => (hQ u y hy).2) a hs hu hp hx'
  have hh := chartP_at (blockAt a F k) x (block_regular hv dk hd U hU a _ (subset_closure hx'))
    (jetValue u ∘ A.proj i) ((lifted_c2 u i ha).contDiffAt ((A.op i).mem_nhds hx))
  unfold localPDE
  rw [sub_eq_zero,hh]
  rw [hp] at ht ⊢
  change descend (Q u u) (liftPoint a.T a.q₀ x) = _ at hq'
  rw [hq'] at ht
  exact ht

#print axioms chart_equation
#print axioms exp_equation
end PolarVolumes.LocalLift

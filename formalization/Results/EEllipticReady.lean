import Results.EEllipticTube
import Results.EEllipticSymbol
import Results.EEllipticBound
import Results.EGeoRefForce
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

theorem pde_ready (C : ChartBlock) (g : Z4 → ℝ)
    {V : Set Z4} (hV : IsOpen V) (hK : IsCompact (closure V))
    (hc : SmoothCoeff (closure V) C) (hp : ∀ x ∈ closure V, (C x).PosDef)
    (hg : ∀ x ∈ closure V, ContDiffAt ℝ ∞ g x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ J : ChartJet, ‖J‖ < δ → ∀ r ε d,
      let P := localPDE C g r ε d
      (∀ᶠ z in 𝓝 (x,J), ContDiffAt ℝ ∞ P z) ∧
      ∃ B : Matrix Idx Idx ℝ, B.PosDef ∧ ∀ H : Lifted.Hess Z4, (∀ a b, H a b = H b a) →
      fderiv ℝ P (x,J) (0,0,0,H) = ∑ i, ∑ j, B i j * H (axis i) (axis j) := by
  have hb (x) (hx : x ∈ closure V) : (chartB C (x,0)).PosDef := by
    rw [chartB_zero C x (hc x hx) (hp x hx).isHermitian]
    exact hp x hx
  obtain ⟨δ,hδ,ht⟩ := small_posDef hK (chartB C) hb
    (fun x hx => chartB_cont C (x,0) (hc _ hx)) (fun x _ J => chartB_symm C (x,J))
  refine ⟨δ,hδ,?_⟩
  intro x hx J hJ r ε d P
  have hx' : x ∈ closure V := subset_closure hx
  refine ⟨?_,chartB C (x,J),ht x hx' J hJ,pde_symbol C g r ε d (x,J) (hc _ hx') (hg _ hx')⟩
  filter_upwards [(continuous_fst.tendsto (x,J)).eventually (hV.eventually_mem hx)] with z hz
  exact pde_smooth C g r ε d z (hc _ (subset_closure hz)) (hg _ (subset_closure hz))

include hv dk hd H in
theorem fixed_coefficients (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (i : I) {s : Set Plane} (a : LiftDomain v z s) (hu : A.U i = domain a.T a.q₀ s)
    (g : A.ZeroSpace α) (hg : ChartSmooth g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A.U i, ∀ J : ChartJet, ‖J‖ < δ → ∀ r ε d,
      let P := localPDE (blockAt a F k) (descend g ∘ A.proj i) r ε d
      (∀ᶠ z in 𝓝 (x,J), ContDiffAt ℝ ∞ P z) ∧
      ∃ B : Matrix Idx Idx ℝ, B.PosDef ∧ ∀ H : Lifted.Hess Z4, (∀ a b, H a b = H b a) →
      fderiv ℝ P (x,J) (0,0,0,H) = ∑ i, ∑ j, B i j * H (axis i) (axis j) := by
  refine pde_ready _ _ (A.op i) (H.compact_chart i) ?_ ?_ (hg i)
  · rw [hu]
    exact block_regular hv dk hd U hU a
  · rw [hu]
    exact fun x hx => (a.patch.positive hv dk hd U hU x (a.valid hx)).inv

#print axioms fixed_coefficients
end PolarVolumes.LocalLift

import Results.SobolevSource
import Results.BoundaryTransfer
import Results.EllipticDivergence
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

open Transverse Input Sublevel
open PentagonToric (Vec)

def ChartLift {K : Set Plane} (U : Barrier K) (r c : ℝ)
    (g m : Model.L K ℝ) : Prop :=
  ∀ (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (s : Set Plane) (S : Plane → Mat₂)
    (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K),
    (∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T) →
    ∀ a : ℝ, 0 < a →
    (∀ w ∈ domain T q₀ s, ∀ v : Idx → ℝ,
      a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S w *ᵥ v)) →
    SmoothCoeff (domain T q₀ s) (inverseBlock S) →
    LocalSolution T q₀ hs hK S r c g m

variable {φ₀ : Plane → ℝ} {p₀ : Plane → Plane} {t : ℝ} {ι : Type} [Fintype ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1600000 in
theorem path_lift (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (ht : t ∈ Ioo (0:ℝ) 1) (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    let p := U.q
    let φ := fun x => f x - c/(3*t)
    Equation f φ₀ p p₀ t c → Normalized f φ₀ p₀ →
    ContDiff ℝ ∞ φ → Gap.Positive φ → ContDiff ℝ ∞ φ₀ → Gap.Positive φ₀ →
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ)
      (D : tests → Model.L (body v z) ℝ)
      (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ),
      PullbackOperator (body v z) φ p D ∧
      (∀ u : tests, m (test (A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (p x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      ∀ g b', (∀ x, x = R (g,b') ↔ m x.1 = b' ∧
        ∀ y, -energy j x.1 y + 3*t * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫) ∧
        m (R (g,b')).1 = b' ∧
        ChartLift U (3*t) (R (g,b')).2 g (j (R (g,b')).1) := by
  intro U f p φ eq hn hφ hp h₀ hp₀
  obtain ⟨W,hw,m,hf,_,hm,hval,D,hD,_,hpa,_,_,R,_,_,hR⟩ :=
    path_operator_core height hv hz T h k dh dk hd ht b c eq hn hφ hp h₀ hp₀
  refine ⟨W,hw,m,D,R,hD,hm,hval,?_⟩
  intro j e g b'
  obtain ⟨_,hr⟩ := hR g b'
  obtain ⟨heq,hx⟩ := (hr _).mp rfl
  refine ⟨hr,heq,?_⟩
  intro T' q₀ s S hs hK hN a ha hel hc
  have pr : Primal (body v z) f p := U.primal.shift b
  have P := at_time T.target pr T.reference ht eq
  have hop := chart_div_ae height hv h k dh dk hd T.target.compact hφ hp h₀ T' q₀ S hs hK P hD hN
  have hf' (q) (hq : q ∈ interior (body v z)) (α : DualPlane) :
      ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α := by
    change _ = cotNorm (fderiv ℝ (Weight.grad v F z k) q) α
    rw [Weight.hessian v F z k hv dk q hq,hf q hq]
  exact source_lift T' q₀ hs hK T.target.compact W hw S (dualMatrix U.g)
    (energy_bridge U T' q₀ S hs hK hN W hf') ha hel hpa hc hop hx

#print axioms path_lift
end PolarVolumes.LocalLift.Sobolev
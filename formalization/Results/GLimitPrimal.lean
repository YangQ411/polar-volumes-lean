import Results.GLimitSubsequence
import Results.GLimitJacobian
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)

open PathCompact

include H in
/-- Pointwise convergence in the original primal coordinates along the
same extracted subsequence, including its positive Jacobian and log ratio. -/
theorem path_II_primal_convergence
    (hr : EntropyReference height hv T.target φ₀ p₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hm : FixedMetricII height hv T δ)
    (hl : UniformLipII)
    {t c : ℕ → ℝ} {t₀ : ℝ}
    {f : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane}
    (ht₀ : Tendsto t atTop (𝓝 t₀))
    (ht : ∀ n, t n ∈ Ico δ 1)
    (h : ∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ p₀ ∧
        Equation (f n) φ₀ (p n) p₀ (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c₀ : ℝ) (u : Plane → ℝ),
      let q := baseGrad u
      Tendsto (t ∘ σ) atTop (𝓝 t₀) ∧ Tendsto (c ∘ σ) atTop (𝓝 c₀) ∧
      Primal (body v z) u q ∧ Normalized u φ₀ p₀ ∧
      Equation u φ₀ q p₀ t₀ c₀ ∧ Reconstructed height hv T.target u q ∧
      ∀ x, Tendsto (fun n => f (σ n) x) atTop (𝓝 (u x)) ∧
        Tendsto (fun n => p (σ n) x) atTop (𝓝 (q x)) ∧
        Tendsto (fun n => jacobian (p (σ n)) x) atTop (𝓝 (jacobian q x)) ∧
        Tendsto (fun n => Real.log (jacobian (p (σ n)) x / jacobian p₀ x)) atTop
          (𝓝 (Real.log (jacobian q x / jacobian p₀ x))) := by
  obtain ⟨σ,hσ,c₀,u,ht',hc',hu,P,hn,he,hR⟩ :=
    path_II_subsequence height hv T H hr hδ hm hl ht₀ ht h
  refine ⟨σ,hσ,c₀,u,ht',hc',P,hn,he,hR,fun x => ⟨hu x,
    gradient_of_values T.target (fun n => (h (σ n)).1) P hu x,?_⟩⟩
  exact second_jacobian_limit T.reference (f:=f ∘ σ) (p:=p ∘ σ) ht' hc' hu
    (fun n => ⟨(h (σ n)).1,(h (σ n)).2.2.1⟩) P he x

#print axioms path_II_primal_convergence
end PolarVolumes.LocalLift

import Results.ZeroShiftPath
import Results.SobolevPath
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix
open Transverse Input Sublevel
open PentagonToric (Vec)

theorem time_at_zero {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane}
    (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    (eq : Equation f f₀ p p₀ 0 0) : AtTime K f f₀ p p₀ 0 := by
  refine ⟨T.convex,T.compact,T.inside,T.balanced,⟨le_rfl,zero_lt_one⟩,A.strict,B.strict,
    A.diff.continuous,B.diff.continuous,A.growth,B.growth,A.directional,B.directional,
    A.image T,B.image T,A.jac,B.jac.continuous,?_⟩
  intro x
  simpa only [jacobian,Sublevel.density,zero_sub,neg_mul] using deshift A B eq x

variable {φ₀ : Plane → ℝ} {p₀ : Plane → Plane} {ι : Type} [Fintype ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
set_option maxHeartbeats 3000000
theorem junction_lift (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    let p := U.q
    First φ₀ p p₀ 1 c → Normalized f φ₀ p₀ →
    ContDiff ℝ ∞ f → Gap.Positive f → ContDiff ℝ ∞ φ₀ → Gap.Positive φ₀ →
    c = 0 ∧ Equation f φ₀ p p₀ 0 0 ∧
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ)
      (D : tests → Model.L (body v z) ℝ)
      (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ),
      PullbackOperator (body v z) f p D ∧
      PolynomialApproximation T.target.compact W hw D ∧
      (∀ u : tests, m (test (A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (p x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      ∀ g b', (R (g,b')).2 = -⟪g,j e⟫ / ‖j e‖^2 ∧
        (∀ x, x = R (g,b') ↔ m x.1 = b' ∧
          ∀ y, -energy j x.1 y - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫) ∧
        m (R (g,b')).1 = b' ∧
        ChartLift U 0 (R (g,b')).2 g (j (R (g,b')).1) := by
  intro U f p eq hn hφ hp h₀ hp₀
  obtain ⟨endpt,W,hw,m,hf,hW,hm,hval,R,M,hM,hR⟩ :=
    path_one_inverse height hv hz T h k dh dk hd ⟨zero_le_one,le_rfl⟩ b c eq hn
  obtain ⟨hc,he⟩ := endpt rfl
  have pr : Primal (body v z) f p := U.primal.shift b
  have P := time_at_zero T.target pr T.reference he
  obtain ⟨D,hD,_⟩ := smooth_operator P hφ hp h₀ W hw (hW hφ)
  have hpa := labelled_core height hv h k dh dk hd T.target.compact hφ hp h₀ hp₀ W hw P (hW hφ) hD
  refine ⟨hc,he,W,hw,m,D,R,hD,hpa,hm,hval,?_⟩
  intro j e g b'
  obtain ⟨_,hd',hr⟩ := hR g b'
  obtain ⟨heq,hx⟩ := (hr _).mp rfl
  refine ⟨hd',hr,heq,?_⟩
  intro T' q₀ s S hs hK hN a ha hel hcoeff
  have hop := chart_div_ae height hv h k dh dk hd T.target.compact hφ hp h₀ T' q₀ S hs hK P hD hN
  have hf' (q) (hq : q ∈ interior (body v z)) (α : DualPlane) :
      ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α := by
    change _ = cotNorm (fderiv ℝ (Weight.grad v F z k) q) α
    rw [Weight.hessian v F z k hv dk q hq,hf q hq]
  apply source_lift T' q₀ hs hK T.target.compact W hw S (dualMatrix U.g)
    (energy_bridge U T' q₀ S hs hK hN W hf') ha hel hpa hcoeff hop
  simpa only [zero_mul,add_zero] using hx

#print axioms time_at_zero
#print axioms junction_lift
end PolarVolumes.LocalLift.Sobolev

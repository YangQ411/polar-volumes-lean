import Results.SobolevPath
import Results.SobolevOrbit
import Results.ChartCover
import Results.BoundaryFamily
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

open Transverse Input Sublevel
open PentagonToric (Vec)

variable {φ₀ : Plane → ℝ} {p₀ : Plane → Plane} {t : ℝ} {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}

set_option maxHeartbeats 1600000 in
theorem atlas_lift (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hg : GoodCone.good v F.next)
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
    FiniteAtlas v z ∧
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
        ∀ (s : Set Plane), IsOpen s → Covered v z s →
        ∃ (i j' : ι) (A' : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (D' : Set Plane)
          (hs : IsOpen s) (hK : s ∩ sector A' q₀ ⊆ body v z),
          Patch v z A' q₀ i j' D' ∧ s ∩ sector A' q₀ = s ∩ body v z ∧
          IsCompact (closure (domain A' q₀ s)) ∧
          let S := remainder v F z A' q₀ i j' k
          SmoothCoeff (domain A' q₀ s) (inverseBlock S) ∧
          (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ w ∈ closure (domain A' q₀ s), ∀ v : Idx → ℝ,
           (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (block (L w) (S (y w)) *ᵥ v) ∧
            v ⬝ᵥ (block (L w) (S (y w)) *ᵥ v) ≤ b * (v ⬝ᵥ v)) ∧
           (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S w *ᵥ v) ∧
            v ⬝ᵥ (inverseBlock S w *ᵥ v) ≤ b * (v ⬝ᵥ v))) ∧
          LocalSolution A' q₀ hs hK S (3*t) (R (g,b')).2 g (j (R (g,b')).1) := by
  intro U f p φ eq hn hφ hp h₀ hp₀
  obtain ⟨W,hw,m,D,R,hD,hm,hval,hR⟩ :=
    path_lift height hv hz T h k dh dk hd ht b c eq hn hφ hp h₀ hp₀
  refine ⟨finite_atlas v F z hv hz hg,W,hw,m,D,R,hD,hm,hval,?_⟩
  intro j e g b'
  obtain ⟨hr,heq,lift⟩ := hR g b'
  refine ⟨hr,heq,?_⟩
  rintro s hs ⟨i,j',A',q₀,D',P,hmaps,hc,hy,hK⟩
  refine ⟨i,j',A',q₀,D',hs,hK,P,Patch.sector_eq v z P s hmaps,hc,?_⟩
  intro S
  obtain ⟨hN,⟨a,ha,hel⟩,hC⟩ := P.geometry hv dk hd U rfl hc hy
  refine ⟨hC,?_,lift A' q₀ s S hs hK hN a ha hel hC⟩
  have cs : ContinuousOn (S ∘ y) (closure (domain A' q₀ s)) :=
    (P.cont dk F).comp y_smooth.continuous.continuousOn (fun w hw => ⟨hy hw,y_quadrant _⟩)
  exact block_elliptic hc L_continuous.continuousOn cs
    (fun w hw => P.positive hv dk hd U rfl w (hy hw))

#print axioms atlas_lift
end PolarVolumes.LocalLift.Sobolev

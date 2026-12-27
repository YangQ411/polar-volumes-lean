import Results.DInverseForward
import Results.CAtlasUpgrade
import Results.TracePrimal
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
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

/-- The supplied admissible stages, with their actual shifts. -/
def InverseStage (f f₀ : Plane → ℝ) (p p₀ : Plane → Plane) (r : ℝ) : Prop :=
  (r = 0 ∧ ∃ t ∈ Icc (0:ℝ) 1, ∃ c, First f₀ p p₀ t c) ∨
    (ContDiff ℝ ∞ f₀ ∧ ∃ t ∈ Ioo (0:ℝ) 1, r = 3*t ∧ ∃ c, Equation f f₀ p p₀ t c)

include hz in
theorem stage_solver [Nonempty ι] (b r : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f φ₀ p₀ → InverseStage f φ₀ U.q p₀ r →
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ)
      (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ),
      (∀ y ∈ interior (body v z), ∀ ξ,
        ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ) ∧
      (∀ u : tests, m (test (Model.A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (U.q x) ∂jacMeasure p₀) ∧
      m (unitTest T.target.compact W hw) = volume.real (body v z) ∧
      Inverse.WeakSolver (J T.target.compact W hw) (unitTest T.target.compact W hw) m r R ∧
      (r = 0 → ∀ g b', (R (g,b')).2 =
        -⟪g,J T.target.compact W hw (unitTest T.target.compact W hw)⟫ /
          ‖J T.target.compact W hw (unitTest T.target.compact W hw)‖^2) := by
  intro U f hn he
  rcases he with ⟨rfl,t,ht,c,eq⟩ | ⟨h₀,t,ht,rfl,c,eq⟩
  · obtain ⟨_,W,hw,m,hf,_,hm,hval,R,_,_,hR⟩ :=
      path_I_inverse_lift height hv h k dh dk hd T hz ht b c eq hn
    refine ⟨W,hw,m,R,hf,hm,hval,?_,fun _ g b' => (hR g b').2.1⟩
    intro g b' x
    simpa only [Inverse.Equation,zero_mul,add_zero] using (hR g b').2.2.1 x
  · have pr : Primal (body v z) (fun x => f x - c/(3*t)) U.q :=
      (U.primal.shift b).shift _
    have hφ := TraceRef.smooth_primal U pr
    obtain ⟨W,hw,m,hf,_,hm,hval,_,_,_,_,_,_,R,_,_,hR⟩ :=
      path_operator_core height hv hz T h k dh dk hd ht b c eq hn hφ
        (Gap.Trace.primal_positive pr hφ) h₀ (Gap.Trace.primal_positive T.reference h₀)
    exact ⟨W,hw,m,R,hf,hm,hval,fun g b' => (hR g b').2,
      fun he => False.elim ((mul_pos (by norm_num : (0:ℝ) < 3) ht.1).ne' he)⟩

#print axioms stage_solver
end PolarVolumes.LocalLift

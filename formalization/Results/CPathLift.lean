import Results.OpenJunction
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix
open Transverse Input Sublevel
open PentagonToric (Vec)
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000

/-- The implication is required for every weak input on one fixed metric
graph. No mean condition or membership in an inverse's image is used. -/
def AllChartLifts {K : Set Plane} (U : Barrier K) (r : ℝ) (hk : IsCompact K)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W) : Prop :=
  let j := J hk W hw
  let e := unitTest hk W hw
  ∀ (x : space hk W hw) (g : Model.L K ℝ) (d : ℝ),
    (∀ Y, -energy j x Y + r * ⟪j x,j Y⟫ - d * ⟪j e,j Y⟫ = ⟪g,j Y⟫) →
    ChartLift U r d g (j x)

variable {φ φ₀ : Plane → ℝ} {p₀ : Plane → Plane} {t : ℝ} {ι : Type} [Fintype ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z))

theorem arbitrary_chart_lift (hφ : ContDiff ℝ ∞ φ) (hp : Gap.Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Gap.Positive φ₀)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ α,
      ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    AtTime (body v z) φ φ₀ U.q p₀ t → ∀ r, AllChartLifts U r hk W hw := by
  intro U P r
  have hW := path_factor height hv h k dh dk hd hk hf hφ P.grad
  obtain ⟨D,hD,_⟩ := smooth_operator P hφ hp h₀ W hw hW
  have hpa := labelled_core height hv h k dh dk hd hk hφ hp h₀ hp₀ W hw P hW hD
  intro x g d hx T q₀ s S hs hK hN a ha hel hc
  have hop := chart_div_ae height hv h k dh dk hd hk hφ hp h₀ T q₀ S hs hK P hD hN
  have hf' (q) (hq : q ∈ interior (body v z)) (α : DualPlane) :
      ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α := by
    change _ = cotNorm (fderiv ℝ (Weight.grad v F z k) q) α
    rw [Weight.hessian v F z k hv dk q hq,hf q hq]
  exact source_lift T q₀ hs hK hk W hw S (dualMatrix U.g)
    (energy_bridge U T q₀ S hs hK hN W hf') ha hel hpa hc hop hx

variable [Nonempty ι]

theorem actual_chart_lift (hφ : ContDiff ℝ ∞ φ) (hp : Gap.Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Gap.Positive φ₀) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    AtTime (body v z) φ φ₀ U.q p₀ t →
      ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
        (∀ y ∈ interior (body v z), ∀ α,
          ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) ∧
        ∀ r, AllChartLifts U r hk W hw := by
  intro U P
  have hs (y) (hy : y ∈ body v z) : ContinuousAt (fderiv ℝ k) y :=
    (dk y hy).continuousAt_fderiv (by simp)
  have he := Weight.axes v F z h k hv dh dk hd height hk
  obtain ⟨W,hw,hf⟩ := labelled_weight hv (fderiv ℝ k) hs hd he
  exact ⟨W,hw,hf,arbitrary_chart_lift height hv h k dh dk hd hk hφ hp h₀ hp₀ W hw hf P⟩

variable (T : PathData (body v z) φ₀ p₀)

theorem path_II_chart_lift (ht : t ∈ Ioo (0:ℝ) 1) (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    let ψ := fun x => f x - c/(3*t)
    Equation f φ₀ U.q p₀ t c →
    ContDiff ℝ ∞ ψ → Gap.Positive ψ → ContDiff ℝ ∞ φ₀ → Gap.Positive φ₀ →
      ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
        (∀ y ∈ interior (body v z), ∀ α,
          ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) ∧
        AllChartLifts U (3*t) T.target.compact W hw := by
  intro U f ψ eq hφ hp h₀ hp₀
  have pr : Primal (body v z) f U.q := U.primal.shift b
  have P := at_time T.target pr T.reference ht eq
  obtain ⟨W,hw,hf,hall⟩ := actual_chart_lift height hv h k dh dk hd T.target.compact
    hφ hp h₀ hp₀ P
  exact ⟨W,hw,hf,hall (3*t)⟩

theorem junction_chart_lift (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    First φ₀ U.q p₀ 1 c →
    ContDiff ℝ ∞ f → Gap.Positive f → ContDiff ℝ ∞ φ₀ → Gap.Positive φ₀ →
      c = 0 ∧ Equation f φ₀ U.q p₀ 0 0 ∧
      ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
        (∀ y ∈ interior (body v z), ∀ α,
          ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) ∧
        AllChartLifts U 0 T.target.compact W hw := by
  intro U f eq hφ hp h₀ hp₀
  have pr : Primal (body v z) f U.q := U.primal.shift b
  obtain ⟨hc,he⟩ := T.join c f U.q pr eq
  have P := time_at_zero T.target pr T.reference he
  obtain ⟨W,hw,hf,hall⟩ := actual_chart_lift height hv h k dh dk hd T.target.compact
    hφ hp h₀ hp₀ P
  exact ⟨hc,he,W,hw,hf,hall 0⟩

theorem path_II_zero_chart_lift (b c : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Equation f φ₀ U.q p₀ 0 c →
    ContDiff ℝ ∞ f → Gap.Positive f → ContDiff ℝ ∞ φ₀ → Gap.Positive φ₀ →
      c = 0 ∧ Equation f φ₀ U.q p₀ 0 0 ∧
      ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
        (∀ y ∈ interior (body v z), ∀ α,
          ‖W y α‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) α) ∧
        AllChartLifts U 0 T.target.compact W hw := by
  intro U f eq
  have H : First φ₀ U.q p₀ 1 c := by
    intro x
    simpa [ricci] using eq x
  exact junction_chart_lift height hv h k dh dk hd T b c H

#print axioms path_II_zero_chart_lift
#print axioms arbitrary_chart_lift
#print axioms actual_chart_lift
#print axioms path_II_chart_lift
#print axioms junction_chart_lift
end PolarVolumes.LocalLift.Sobolev

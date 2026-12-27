import Results.GCompactFixed
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace Expo
open Transverse.Label OpenPath
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)

open PathCompact Schauder



omit [Finite I] in
/-- One subsequence for the scalar, all potential values on the closed body
and second jets throughout fixed neighborhoods in every local lift. -/
theorem extract_second (H : Genuine v z A) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun y => U.ψ y - b
    ∀ T : PathData (body v z) φ₀ U.q, ∀ {δ : ℝ}, 0 < δ → FixedMetricII height hv T δ → UniformLipII →
    ∀ (w f : ℕ → Plane → ℝ) (p : ℕ → Plane → Plane) (t c : ℕ → ℝ),
      (∀ n, t n ∈ Ico δ 1) →
      (∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ U.q ∧
        Equation (f n) φ₀ (p n) U.q (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n) ∧
        ContDiff ℝ ∞ (w n) ∧ ∀ x, w n (U.q x) = f n x - φ₀ x) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c₀ : ℝ) (W : Plane → ℝ),
        Tendsto (c ∘ σ) atTop (𝓝 c₀) ∧ ContinuousOn W (body v z) ∧
        (∀ q ∈ body v z, Tendsto (fun n => w (σ n) q) atTop (𝓝 (W q))) ∧
        ∀ {s : Set Plane} (a : LiftDomain v z s), IsOpen s →
          ∀ x ∈ domain a.T a.q₀ s, ∃ g, InverseJet (coordinate a F) x g ∧
            ∀ᶠ y in 𝓝 (coordinate a F x),
              Tendsto (fun n => chartEntries ((refPot a F b + pull a (w (σ n))) ∘ g) y) atTop
                (𝓝 (chartEntries ((refPot a F b + pull a W) ∘ g) y)) := by
  intro U φ₀ T δ hδ hm hl w f p t c ht h
  have hb {s : Set Plane} (a : LiftDomain v z s) (hs : IsOpen s)
      (x) (hx : x ∈ domain a.T a.q₀ s) :=
    extract_bounds_II height hv dh dk hd hk b a hs x hx T hδ hm hl w f p t c ht h
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨M,D,B,R,_,_,_,hctrl⟩ := hm
  have hmem : Metric.closedBall (0:ℝ) D ∈ l.map c := by
    apply Ultrafilter.mem_map.mpr
    refine Eventually.of_forall (f:=(l : Filter ℕ)) fun n => ?_
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact (hctrl _ _ _ _ (ht n) (h n).1 (h n).2.1 (h n).2.2.1 (h n).2.2.2.1).1.1
  obtain ⟨c₀,_,hc⟩ := (isCompact_closedBall (0:ℝ) D).ultrafilter_le_nhds' _ hmem
  obtain ⟨σ,hσ,r,W,hr,hW,hw⟩ := sample_diagonal (c:=c) (body_limit b H hb) ⟨c₀,hc⟩
  exact ⟨σ,hσ,r,W,hr,hW,hw,fun a hs x hx => (hb a hs x hx).pull_jets hw⟩

#print axioms extract_second
end Expo
end PolarVolumes.LocalLift

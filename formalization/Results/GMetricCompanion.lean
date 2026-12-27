import Results.GMetricClosure
import Results.GMetricRicci
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)



/-- The actual metric in a fixed exponential frame satisfies the signed Ricci
identity on every chart, including points on either coordinate axis. -/
theorem fixed_ricci_II (a : LiftDomain v z s) (hs : IsOpen s)
    (x : Z) (hx : x ∈ domain a.T a.q₀ s) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    ∀ T : PathData (body v z) φ₀ U.q, ∀ {δ : ℝ}, FixedMetricII height hv T δ →
    ∃ (V : Calabi.Patch) (g : Z → Z),
      coordinate a F x ∈ V.dom ∧ InverseJet (coordinate a F) x g ∧
      ∃ hφ : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ (refPot a F b ∘ g) y,
      ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
        t ∈ Ico δ 1 → Primal (body v z) f p → Normalized f φ₀ U.q →
        Equation f φ₀ p U.q t c → Reconstructed height hv T.target f p →
        ∀ w : Plane → ℝ, ContDiff ℝ ∞ w → (∀ x, w (U.q x) = f x - φ₀ x) →
        ∃ m : Calabi.Metric V,
          (∀ (y : V.dom) i j, Calabi.ev y (m.G i j) =
            OpenPath.matrix (complexHess ((refPot a F b + pull a w) ∘ g) y) j i) ∧
          ∀ j i, m.P j i = -(Calabi.cn (U:=V) (3*t:ℂ) * m.G j i) -
            Calabi.cn (U:=V) (3*(1-t):ℂ) * Calabi.B j (Calabi.D i (Calabi.rlift (U:=V) (refPot a F b ∘ g) hφ)) := by
  intro U φ₀ T δ hm
  obtain ⟨W,g,μ,C,hW,hxW,hg,hμ,_,h,hh⟩ :=
    fixed_neighborhood_II height hv dh dk hd hk b a hs x hx T hm
  let V : Calabi.Patch := ⟨W,hW⟩
  have hφ : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ (refPot a F b ∘ g) y :=
    fun y hy => (h y hy).2.2.2.2.1
  refine ⟨V,g,hxW,hg,hφ,?_⟩
  intro t c f p ht P hn hp hr w hw hew
  let u := (refPot a F b + pull a w) ∘ g
  have hu : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ u y := by
    intro y hy
    exact (hφ y hy).add ((pull_smooth a hw).contDiffAt.comp y (h y hy).2.2.2.1)
  have hj := hh t c f p ht P hn hp hr w hw hew
  apply Calabi.fixed_ricci_form_II u (refPot a F b ∘ g)
    (Real.log ((linearPart a.T).det ^ 2 * 9) + c) t hu hφ
    (fun y hy => hμ.trans_le (hj _ hy).2.1)
  intro y hy
  obtain ⟨hw',hχ,hg',_⟩ := h y hy
  have hρ := chart_volume_II height hv dh dk hd hk b a hs g y hw' hχ hg'
  change Real.log (determinant (complexHess ((refPot a F b + pull a w) ∘ g) y)) = _
  rw [(hj y hy).2.2.2.1,hρ]
  change _ = _ - _ * (refPot a F b (g y) + pull a w (g y)) - _ * refPot a F b (g y)
  rw [Function.comp_apply]
  ring

#print axioms fixed_ricci_II
end Expo
end PolarVolumes.LocalLift

import Results.FCompactExtract
import Results.GLimitBounds
import Results.GMetricNeighborhood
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


theorem extract_bounds_II (a : LiftDomain v z s) (hs : IsOpen s)
    (x : Z) (hx : x ∈ domain a.T a.q₀ s) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun y => U.ψ y - b
    ∀ T : PathData (body v z) φ₀ U.q, ∀ {δ : ℝ}, 0 < δ → FixedMetricII height hv T δ → UniformLipII →
    ∀ (w f : ℕ → Plane → ℝ) (p : ℕ → Plane → Plane) (t c : ℕ → ℝ),
      (∀ n, t n ∈ Ico δ 1) →
      (∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ U.q ∧
        Equation (f n) φ₀ (p n) U.q (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n) ∧
        ContDiff ℝ ∞ (w n) ∧ ∀ x, w n (U.q x) = f n x - φ₀ x) →
      LiftBound a F b w x := by
  intro U φ₀ T δ hδ hm hl w f p t c ht h
  obtain ⟨V,g,m,C,hV,hx',hg,h₁,h₂,h₃,h₄⟩ :=
    fixed_neighborhood_II height hv dh dk hd hk b a hs x hx T hm
  let φ := refPot a F b ∘ g
  let ρ := refRicci a F b ∘ g
  let d := fun n => (refPot a F b + pull a (w n)) ∘ g
  have hφ (ζ) (hζ : ζ ∈ V) : ContDiffAt ℝ ∞ φ ζ ∧ ContDiffAt ℝ ∞ ρ ζ ∧
      0 < determinant (complexHess φ ζ) := (h₃ ζ hζ).2.2.2.2
  have he (n) (ζ) (hζ : ζ ∈ V) :
      let B := complexHess (d n) ζ
      ContDiffAt ℝ ∞ (d n) ζ ∧ |d n ζ - φ ζ| ≤ C ∧
      m ≤ B.a ∧ m ≤ determinant B ∧ blockTrace B ≤ C ∧
      Real.log (determinant B) = Real.log (determinant (complexHess φ ζ)) +
        ρ ζ - 3*t n*(d n ζ - φ ζ) + c n := by
    obtain ⟨P,hn,hp,hr,hw,hew⟩ := h n
    obtain ⟨ha,hdet,htr,he,hpot⟩ := h₄ _ _ _ _ (ht n) P hn hp hr (w n) hw hew ζ hζ
    refine ⟨(hφ ζ hζ).1.add ((pull_smooth a hw).contDiffAt.comp ζ (h₃ ζ hζ).2.2.2.1),
      ?_,ha,hdet,htr,?_⟩
    simpa only [d,φ,Function.comp_apply,Pi.add_apply,add_sub_cancel_left] using hpot
    simpa only [d,φ,ρ,Function.comp_apply,Pi.add_apply,add_sub_cancel_left] using he
  have hχ := (genuine hv dk hd U rfl a (a.valid (subset_closure hx))).1
  refine ⟨hχ.continuousAt,V,g,hV,hx',hg,?_,local_bounds_II hl hV h₁ h₂ hφ (fun n => ⟨hδ.le.trans (ht n).1,(ht n).2.le⟩) he⟩
  intro y hy
  have hc : liftPoint a.T a.q₀ (g y) ∈ s ∩ body v z := by
    rw [← a.image]
    exact mem_image_of_mem _ (h₃ y hy).1
  exact ⟨hc.2,(hφ y hy).1.continuousAt⟩

#print axioms extract_bounds_II
end Expo
end PolarVolumes.LocalLift

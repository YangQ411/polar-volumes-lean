import Results.FCompactExtract
import Results.FLimitChart
import Results.FLimitNormalize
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



lemma pull_germ {a : LiftDomain v z s} (hs : IsOpen s)
    {x} (hx : x ∈ domain a.T a.q₀ s) {W V : Plane → ℝ} (he : EqOn W V (body v z)) :
    pull a W =ᶠ[𝓝 x] pull a V := by
  filter_upwards [(hs.preimage (lift_smooth a.T a.q₀).continuous).mem_nhds hx] with y hy
  have hm : liftPoint a.T a.q₀ y ∈ s ∩ body v z := by
    rw [← a.image]
    exact mem_image_of_mem _ hy
  exact he hm.2

lemma inverse_germ {χ g k : Z → Z} {x} (hg : InverseJet χ x g) (hk : InverseJet χ x k) :
    Tendsto g (𝓝 (χ x)) (𝓝 x) ∧ g =ᶠ[𝓝 (χ x)] k := by
  have ht := hg.smooth.continuousAt.tendsto
  rw [hg.left.self_of_nhds] at ht
  refine ⟨ht,?_⟩
  filter_upwards [ht.eventually hk.left,hg.right] with y hy hy'
  exact hy.symm.trans (congrArg k hy')

omit [Finite I] in
/-- The limiting potential remains normalized. The determinant equation
and full second jet convergence refer to the same local inverse. -/
theorem extract_passage (H : Genuine v z A) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun y => U.ψ y - b
    ∀ T : PathData (body v z) φ₀ U.q, FixedMetric height hv T → UniformLip →
    ∀ (w f : ℕ → Plane → ℝ) (p : ℕ → Plane → Plane) (t c : ℕ → ℝ) (t₀ : ℝ),
      Tendsto t atTop (𝓝 t₀) →
      (∀ n, t n ∈ Icc (0:ℝ) 1) →
      (∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ U.q ∧
        First φ₀ (p n) U.q (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n) ∧
        ContDiff ℝ ∞ (w n) ∧ ∀ x, w n (U.q x) = f n x - φ₀ x) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c₀ : ℝ) (W : Plane → ℝ),
        Tendsto (t ∘ σ) atTop (𝓝 t₀) ∧ Tendsto (c ∘ σ) atTop (𝓝 c₀) ∧ ContinuousOn W (body v z) ∧
        (∀ q ∈ body v z, Tendsto (fun n => w (σ n) q) atTop (𝓝 (W q))) ∧
        Normalized (fun x => φ₀ x + W (U.q x)) φ₀ U.q ∧
        ∀ {s : Set Plane} (a : LiftDomain v z s), IsOpen s →
          ∀ x ∈ domain a.T a.q₀ s, ContDiffAt ℝ ∞ (pull a W) x ∧
          ∃ g, InverseJet (coordinate a F) x g ∧
            determinant (complexHess ((refPot a F b + pull a W) ∘ g) (coordinate a F x)) =
              determinant (complexHess (refPot a F b ∘ g) (coordinate a F x)) *
                Real.exp (t₀ * refRicci a F b x + c₀) ∧
            ∀ᶠ y in 𝓝 (coordinate a F x),
              Tendsto (fun n => chartEntries ((refPot a F b + pull a (w (σ n))) ∘ g) y) atTop
                (𝓝 (chartEntries ((refPot a F b + pull a W) ∘ g) y)) := by
  intro U φ₀ T hm hl w f p t c t₀ ht₀ ht h
  obtain ⟨σ,hσ,c₀,W,hc,hW,hw,hj⟩ :=
    extract_first height hv dh dk hd hk b H T hm hl w f p t c ht h
  have hts := ht₀.comp hσ.tendsto_atTop
  refine ⟨σ,hσ,c₀,W,hts,hc,hW,hw,?_,?_⟩
  · exact normalized_subsequence height hv T hm (f:=f) (p:=p) (c:=c) ht
      (fun n => ⟨(h n).1,(h n).2.1,(h n).2.2.1,(h n).2.2.2.1⟩)
      (fun n => (h n).2.2.2.2.2) hw
  intro s a hs x hx
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let V := fun q => limUnder (l : Filter ℕ) (fun n => w (σ n) q)
  have he : EqOn W V (body v z) := fun y hy =>
    ((hw y hy).mono_left (Ultrafilter.of_le _)).limUnder_eq.symm
  have hwv := pull_germ (a:=a) hs hx he
  obtain ⟨hsm,k,hk',hd⟩ :=
    chart_passage height hv dh dk hd hk b a hs x hx T hm hl
      (w ∘ σ) (f ∘ σ) (p ∘ σ) (t ∘ σ) (c ∘ σ) l t₀ c₀
      (hts.mono_left (Ultrafilter.of_le _)) (hc.mono_left (Ultrafilter.of_le _))
      (fun n => ht (σ n)) (fun n => h (σ n))
  obtain ⟨g,hg,hj⟩ := hj a hs x hx
  refine ⟨hsm.congr_of_eventuallyEq hwv,g,hg,?_,hj⟩
  obtain ⟨hgt,heg⟩ := inverse_germ hg hk'
  have hbase : refPot a F b ∘ g =ᶠ[𝓝 (coordinate a F x)] refPot a F b ∘ k :=
    heg.fun_comp _
  have hpot : (refPot a F b + pull a W) ∘ g =ᶠ[𝓝 (coordinate a F x)] (refPot a F b + pull a V) ∘ k := by
    filter_upwards [hgt.eventually hwv,heg] with y hy hey
    simp only [Function.comp_apply,Pi.add_apply]
    rw [hy,hey]
  rw [complexHess_congr hpot,complexHess_congr hbase]
  exact hd

#print axioms extract_passage
end Expo
end PolarVolumes.LocalLift
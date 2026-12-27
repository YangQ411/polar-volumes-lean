import Results.GPathSolved
import Results.GLimitPullback
import Results.GCompactPassage
import Results.GLimitExact
import Results.GLimitDeterminant
import Results.GLimitNormalize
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

open Expo PathCompact OpenPath

include H in
/-- An arbitrary sequence of normalized solutions admits a common
subsequence converging to the exact normalized, admissible limit. -/
theorem path_II_subsequence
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
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c₀ : ℝ) (F₀ : Plane → ℝ),
      Tendsto (t ∘ σ) atTop (𝓝 t₀) ∧ Tendsto (c ∘ σ) atTop (𝓝 c₀) ∧
      (∀ x, Tendsto (fun n => f (σ n) x) atTop (𝓝 (F₀ x))) ∧
      Primal (body v z) F₀ (baseGrad F₀) ∧ Normalized F₀ φ₀ p₀ ∧
      Equation F₀ φ₀ (baseGrad F₀) p₀ t₀ c₀ ∧ Reconstructed height hv T.target F₀ (baseGrad F₀) := by
  have hk := T.target.compact
  obtain ⟨dh,dk,hd,b,hφ,hp⟩ := hr
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
  change φ₀ = (fun x => U.ψ x - b) at hφ
  change p₀ = U.q at hp
  subst φ₀ p₀
  let φ₀ := fun x => U.ψ x - b
  have hr : EntropyReference height hv T.target φ₀ U.q := ⟨dh,dk,hd,b,rfl,rfl⟩
  have hmb := hm
  obtain ⟨M,D,B,R,_,_,_,hctrl⟩ := hmb
  choose w hw he using fun n => second_fixed_rep height hv T H hr (h n).1 (h n).2.2.1 (ht n).2
    (D:=D) (fun x => ((hctrl _ _ _ _ (ht n) (h n).1 (h n).2.1 (h n).2.2.1 (h n).2.2.2).1.2 x).2.2)
    (h n).2.2.2
  obtain ⟨σ,hσ,c₀,W,ht',hc',hWcont,hW,hn,hj⟩ :=
    extract_passage_II height hv dh dk hd hk b H T hδ hm hl w f p t c t₀ ht₀ ht
      (fun n => ⟨(h n).1,(h n).2.1,(h n).2.2.1,(h n).2.2.2,hw n,he n⟩)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (W ∘ A.proj i) (A.U i) := by
    intro i
    obtain ⟨s,ho,a,hU,hp⟩ := H.1 i
    rw [hp,hU]
    exact fun x hx => (hj a ho x hx).1.contDiffWithinAt
  have hr' := second_lift_determinant height hv dh dk hd hk b H W hsm t₀ c₀ (by
    intro i s a ho hU _ x hx
    obtain ⟨g,hg,hdet,_⟩ := (hj a ho x (hU ▸ hx)).2
    exact ⟨g,hg,hdet⟩)
  obtain ⟨P,hF,hR⟩ := exact_second_limit height hv T H hr W hWcont hsm t₀ c₀ hr'
  refine ⟨σ,hσ,c₀,fun x => φ₀ x + W (U.q x),ht',hc',?_,P,hn,hF,hR⟩
  intro x
  have he' : ∀ n, w n (U.q x) = f n x - φ₀ x := fun n => he n x
  simpa only [he',add_sub_cancel] using
    (tendsto_const_nhds (x:=φ₀ x)).add (hW _ (interior_subset (U.mem x)))

include H in
theorem path_II_limit_exact
    (hr : EntropyReference height hv T.target φ₀ p₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hm : FixedMetricII height hv T δ)
    (hl : UniformLipII)
    {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (hs : ∀ n, t n ∈ Ico δ 1 ∧ PathIISolved height hv T (t n)) :
    PathIISolved height hv T t₀ := by
  choose f p c h using fun n => (hs n).2
  obtain ⟨_,_,c₀,F₀,_,_,_,h'⟩ :=
    path_II_subsequence height hv T H hr hδ hm hl ht (fun n => (hs n).1) h
  exact ⟨F₀,baseGrad F₀,c₀,h'⟩

#print axioms path_II_subsequence
#print axioms path_II_limit_exact
end PolarVolumes.LocalLift

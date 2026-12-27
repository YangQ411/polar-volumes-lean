import Results.FLimitNormalize
import Results.GMetricReal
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


/-- A normalized sequence of actual solutions remains normalized for every
pointwise limit of its potential differences in the entropy coordinates. -/
theorem normalized_subsequence_II {δ : ℝ} (hm : FixedMetricII height hv T δ)
    {t c : ℕ → ℝ} {f : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane}
    (ht : ∀ n, t n ∈ Ico δ 1)
    (h : ∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ p₀ ∧
        Equation (f n) φ₀ (p n) p₀ (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n))
    {w : ℕ → Plane → ℝ} {W : Plane → ℝ} {σ : ℕ → ℕ}
    (hw : ∀ n x, w n (p₀ x) = f n x - φ₀ x)
    (he : ∀ q ∈ body v z, Tendsto (fun n => w (σ n) q) atTop (𝓝 (W q))) :
    Normalized (fun x => φ₀ x + W (p₀ x)) φ₀ p₀ := by
  obtain ⟨M,D,B,R,_,_,_,hctrl⟩ := hm
  refine normalized_dct T.target T.reference (M:=M) (u:=W ∘ p₀)
    (fun n => (h (σ n)).1) (fun n => (h (σ n)).2.1) ?_ ?_
  · intro n x
    obtain ⟨P,hn,hp,hr⟩ := h (σ n)
    exact ((hctrl _ _ _ _ (ht _) P hn hp hr).1.2 x).1
  intro x
  have hq : p₀ x ∈ body v z := interior_subset (by
    rw [← T.reference.image T.target]
    exact mem_range_self x)
  simpa only [Function.comp_apply,hw] using he (p₀ x) hq

#print axioms normalized_subsequence_II
end PolarVolumes.LocalLift

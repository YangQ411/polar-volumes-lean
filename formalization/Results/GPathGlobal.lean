import Results.GLimitSubsequence
import Results.GCalabiLip
import Results.GPathTopology
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

open Continuation
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)


variable (hz : z ∈ interior F.body)
variable (T : PathData (body v z) φ₀ p₀) {A : Cover I Z4 Plane} {α : ℝ}
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (hr : EntropyReference height hv T.target φ₀ p₀)

def PositiveEstimates : Prop :=
  ∀ δ ∈ Ioo (0:ℝ) 1, FixedMetricII height hv T δ

variable (hm : PositiveEstimates height hv T) (hj : Junction height hv T A)

include H hr hm in
theorem path_II_positive_limit [Finite I] {t : ℕ → ℝ} {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) (ht : Tendsto t atTop (𝓝 s))
    (hu : ∀ n, t n ∈ Ico (0:ℝ) 1 ∧ PathIISolved height hv T (t n)) :
    PathIISolved height hv T s := by
  obtain ⟨δ,hδ,N,hN,hb⟩ := positive_tail hs ht (fun n => (hu n).1)
  exact path_II_limit_exact height hv T H hr hδ.1 (hm δ hδ) Calabi.path_II_uniform_lip
    hN (fun n => ⟨hb n,(hu (n+N)).2⟩)

include hz H hr hm hj in
theorem path_II_below_one [Finite I] [Nonempty ι] :
    ∀ t ∈ Ico (0:ℝ) 1, PathIISolved height hv T t :=
  path_II_connected height hv hz T H hr hj
    (fun hs ht hu => path_II_positive_limit height hv T H hr hm hs ht hu)

include hz H hr hm hj in
theorem path_II_endpoint [Finite I] [Nonempty ι] :
    PathIISolved height hv T 1 :=
  path_II_positive_limit height hv T H hr hm ⟨zero_lt_one,le_rfl⟩ approach_one.1
    (fun n => ⟨approach_one.2 n,path_II_below_one height hv hz T H hr hm hj _ (approach_one.2 n)⟩)

include hz H hr hm hj in
theorem path_II_global_existence [Finite I] [Nonempty ι] :
    pathIISet height hv T = Icc (0:ℝ) 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, PathIISolved height hv T t := by
  have full : ∀ t ∈ Icc (0:ℝ) 1, PathIISolved height hv T t := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl|hl
    · exact path_II_endpoint height hv hz T H hr hm hj
    exact path_II_below_one height hv hz T H hr hm hj t ⟨ht.1,hl⟩
  exact ⟨Subset.antisymm (fun _ h => h.1) (fun t ht => ⟨ht,full t ht⟩),full⟩

#print axioms path_II_positive_limit
#print axioms path_II_global_existence
#print axioms path_II_endpoint
end PolarVolumes.LocalLift

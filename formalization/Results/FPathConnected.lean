import Results.FLimitSubsequence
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

open PathCompact
variable (hm : FixedMetric height hv T)
include H hr hm in
theorem closed_from_estimate [Finite I] (hlip : UniformLip) :
    IsClosed (pathISet height hv T) := by
  apply IsSeqClosed.isClosed
  intro t t₀ hs ht
  exact ⟨isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun n => (hs n).1),
    path_I_limit_exact height hv T H hr hm hlip ht hs⟩

include hz H hr hm in
theorem full_from_estimate [Finite I] [Nonempty ι] (hlip : UniformLip) :
    pathISet height hv T = Icc (0:ℝ) 1 := by
  let S := pathISet height hv T
  let P := (Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' S
  have hc : IsClosed P := (closed_from_estimate height hv T H hr hm hlip).preimage
    continuous_subtype_val
  have ho : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hu := path_I_relatively_open height hv hz T H (α:=1/2) (by norm_num)
      (by norm_num) hr x.property (show x.val ∈ S from hx).2
    have ht : Tendsto (Subtype.val : Icc (0:ℝ) 1 → ℝ) (𝓝 x) (𝓝[Icc 0 1] x.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y => y.property⟩
    filter_upwards [ht.eventually hu] with s hs
    exact ⟨s.property,hs⟩
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hn : P.Nonempty := ⟨⟨0,h0⟩,h0,path_I_start height hv hz T H (α:=1/2)
    (by norm_num) (by norm_num) hr⟩
  have htot : P = univ := IsClopen.eq_univ ⟨hc,ho⟩ hn
  exact Subset.antisymm (fun _ h => h.1) fun t h =>
    (show (⟨t,h⟩ : Icc (0:ℝ) 1) ∈ P by rw [htot]; exact mem_univ _)
#print axioms full_from_estimate
end PolarVolumes.LocalLift

import Results.GPathOpen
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

theorem positive_tail {t : ℕ → ℝ} {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : Tendsto t atTop (𝓝 s)) (hm : ∀ n, t n ∈ Ico (0:ℝ) 1) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∃ N : ℕ, Tendsto (fun n => t (n+N)) atTop (𝓝 s) ∧
      ∀ n : ℕ, t (n+N) ∈ Ico δ 1 := by
  have hδ : s/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hs.1,(half_lt_self hs.1).trans_le hs.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds (half_lt_self hs.1)))
  exact ⟨_,hδ,N,(tendsto_add_atTop_iff_nat N).mpr ht,fun n =>
    ⟨(hN _ (Nat.le_add_left _ _)).le, (hm _).2⟩⟩

def approachOne (n : ℕ) : ℝ := 1 - (1/2:ℝ)^n

theorem approach_one :
    Tendsto approachOne atTop (𝓝 1) ∧ ∀ n, approachOne n ∈ Ico (0:ℝ) 1 := by
  constructor
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    unfold approachOne
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub h
  intro n
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),sub_lt_self _ (by positivity)⟩

include hz H hr in
theorem path_II_connected [Finite I] [Nonempty ι] (hj : Junction height hv T A)
    (hc : ∀ {t : ℕ → ℝ} {s : ℝ}, s ∈ Ioc (0:ℝ) 1 → Tendsto t atTop (𝓝 s) →
      (∀ n, t n ∈ Ico (0:ℝ) 1 ∧ PathIISolved height hv T (t n)) →
      PathIISolved height hv T s) :
    ∀ t ∈ Ico (0:ℝ) 1, PathIISolved height hv T t := by
  let P := {x : Ico (0:ℝ) 1 | PathIISolved height hv T x}
  have h0 := path_II_start height hv T hj
  have hcl : IsClosed P := by
    apply IsSeqClosed.isClosed
    intro t x he ht
    rcases x.property.1.eq_or_lt with h|h
    · change PathIISolved height hv T x.val
      rwa [← h]
    exact hc ⟨h,x.property.2.le⟩ (continuous_subtype_val.continuousAt.tendsto.comp ht)
      (fun n => ⟨(t n).property,he n⟩)
  have ho : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hu := path_II_relatively_open height hv hz T H (α:=1/2) (by norm_num)
      (by norm_num) hr x.property hx
    have ht : Tendsto (Subtype.val : Ico (0:ℝ) 1 → ℝ) (𝓝 x) (𝓝[Ico 0 1] x.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y => y.property⟩
    exact ht.eventually hu
  have hn : P.Nonempty := ⟨⟨0,le_rfl,zero_lt_one⟩,h0⟩
  let : PreconnectedSpace (Ico (0:ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have htot : P = univ := IsClopen.eq_univ ⟨hcl,ho⟩ hn
  intro t ht
  exact (show (⟨t,ht⟩ : Ico (0:ℝ) 1) ∈ P by rw [htot]; exact mem_univ _)
#print axioms path_II_connected
end PolarVolumes.LocalLift

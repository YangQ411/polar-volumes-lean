import Results.EGeoRefMove
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet


variable {K : Set Plane}

def localExt (K : Set Plane) (f : Plane → Plane) (q : Plane) :=
  ∃ t : Plane → Plane, ContDiffAt ℝ ∞ t q ∧
    ∀ᶠ x in 𝓝 q, x ∈ interior K → t x = f x

theorem glue (V : Barrier K) (f : Plane → Plane)
    (hf : ∀ q ∈ K, localExt K f q)
    (hm : ∀ q ∈ interior K, f q ∈ K) :
    ∃ t : Plane → Plane, EqOn t f (interior K) ∧ MapsTo t K K ∧
      ∀ q ∈ K, ∃ T : Plane → Plane, ContDiffAt ℝ ∞ T q ∧
        ∀ᶠ x in 𝓝 q, x ∈ K → t x = T x := by
  let t (q : Plane) := limUnder (𝓝[interior K] q) f
  have hn (q : Plane) (hq : q ∈ K) : (𝓝[interior K] q).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [V.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,V.inside⟩]
    exact subset_closure hq
  have ht (q : Plane) (hq : q ∈ K) (T : Plane → Plane) (hT : ContinuousAt T q)
      (eT : ∀ᶠ x in 𝓝 q, x ∈ interior K → T x = f x) : t q = T q := by
    have := hn q hq
    have h : Tendsto f (𝓝[interior K] q) (𝓝 (T q)) :=
      (hT.tendsto.mono_left (nhdsWithin_le_nhds (s:=interior K))).congr' (by
        filter_upwards [eT.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
          with x hx hy using hx hy)
    exact h.limUnder_eq
  refine ⟨t,?_,?_,?_⟩
  · intro q hq
    obtain ⟨T,hT,eT⟩ := hf q (interior_subset hq)
    exact (ht q (interior_subset hq) T hT.continuousAt eT).trans (eT.self_of_nhds hq)
  · intro q hq
    have := hn q hq
    obtain ⟨T,hT,eT⟩ := hf q hq
    rw [ht q hq T hT.continuousAt eT]
    apply V.compact.isClosed.mem_of_tendsto
      (hT.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=interior K)))
    filter_upwards [eT.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hy
    rw [hx hy]
    exact hm x hy
  intro q hq
  obtain ⟨T,hT,eT⟩ := hf q hq
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr eT,(hT.of_le (m:=1) (by simp)).eventually (by simp)] with x hx hu
  exact fun hy => ht x hy T hu.continuousAt hx

#print axioms glue
end FluxJet
end PolarVolumes.LocalLift

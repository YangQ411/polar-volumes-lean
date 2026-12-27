import Results.EBanachQuadrant
import Results.EBanachPatch

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set Axis
open scoped ContDiff Topology
set_option maxHeartbeats 1350000

theorem cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E} (ho : IsOpen s) (hx : x ∈ s) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ s ∧
      ∀ᶠ y in 𝓝 x, χ y = 1 := by
  have hk : IsCompact ({x} : Set E) := isCompact_singleton
  obtain ⟨V,hv,hkv,hvu,hcv⟩ :=
    exists_open_between_and_isCompact_closure hk ho (singleton_subset_iff.mpr hx)
  obtain ⟨W,hw,hkw,hwv⟩ := hk.exists_isOpen_closure_subset (hv.mem_nhdsSet.2 hkv)
  obtain ⟨χ,hχ,_,hsp,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=⊤) hv isClosed_closure hwv
  have ht : tsupport χ = closure V := by rw [tsupport,hsp]
  refine ⟨χ,hχ,by rw [HasCompactSupport,ht]; exact hcv,by rw [ht]; exact hvu,?_⟩
  filter_upwards [hw.mem_nhds (hkw (mem_singleton x))] with y hy
  exact (h1 y).mp (subset_closure hy)

theorem quadrant_global {f : XY → ℝ} (hf : ContDiffOn ℝ ∞ f closedQ) :
    ∃ g : XY → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f closedQ := by
  apply patch (isClosed_Ici.prod isClosed_Ici)
  intro x hx
  obtain ⟨χ,hχ,hc,_,h1⟩ := cutoff isOpen_univ (mem_univ x)
  have hz : vanishes closedQ (fun y => χ y * f y) := by
    obtain ⟨M,hM⟩ := (show IsCompact (tsupport χ) from hc).isBounded.exists_norm_le
    refine ⟨M,fun y hy he => ?_⟩
    have hn : y ∉ Function.support χ := fun h => he.not_ge (hM y (subset_closure h))
    simp [Function.notMem_support.mp hn]
  obtain ⟨g,hg,he⟩ := quadrant_extension (hχ.contDiffOn.mul hf) hz
  refine ⟨g,hg.contDiffAt,?_,Eventually.of_forall fun _ => hg.contDiffAt⟩
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hu
  simpa [hy] using he hu

theorem smooth_even_descent {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) (he : parity f) :
    ∃ g : XY → ℝ, ContDiff ℝ ∞ g ∧ ∀ a b : ℝ, g (a^2/4,b^2/4) = f (a,b) := by
  obtain ⟨g,hg,h⟩ := quadrant_global (down_smooth hf he)
  refine ⟨g,hg,fun a b => Eq.trans (h ?_) (down_value he a b)⟩
  change (a^2/4,b^2/4) ∈ closedQ
  exact ⟨show 0 ≤ a^2/4 by positivity,show 0 ≤ b^2/4 by positivity⟩

#print axioms smooth_even_descent
end PolarVolumes.LocalLift.Seeley

import Geo.ForwardEligible
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
namespace Extremal
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Geo Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 3500
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}


def localTerm (D : J → OpenPartialHomeomorph M Coord) (Z : J → Domain → Domain)
    (A : M → ℝ) (i : J) (φ : Domain → ℝ) (y : M) :=
  if y ∈ (D i).source then φ (Vol.chart D i y) * A y +
    fderiv ℝ φ (Vol.chart D i y) (Z i (Vol.chart D i y)) else 0

namespace Part
variable (h : Link k D g ξ η a b ν)

def ϕ (D : J → OpenPartialHomeomorph M Coord) (i : J) (ρ : M → ℝ) :=
  ρ ∘ (Vol.chart D i).symm

include h in
theorem all_target (i : J) (x : Domain) : x ∈ (Vol.chart D i).target :=
  ⟨trivial,h.metric.2.1 i _⟩

theorem chart_fw (p : M) {y : M} (hy : y ∈ (D (h.idx p)).source) :
    ContMDiffAt 𝓘(ℝ,Coord) 𝓘(ℝ,Domain) ∞ (Vol.chart D (h.idx p)) y := by
  let _ := h.manifold
  have hc : ContMDiffOn 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) ∞ (D (h.idx p)) (D (h.idx p)).source := by
    rw [← h.idx_eq]
    exact contMDiffOn_chart
  exact (modelEquiv.contDiff.contMDiff _).comp y
    (hc.contMDiffAt ((D (h.idx p)).open_source.mem_nhds hy))

theorem chart_bw (p : M) (x : Domain) :
    ContMDiffAt 𝓘(ℝ,Domain) 𝓘(ℝ,Coord) ∞ (Vol.chart D (h.idx p)).symm x := by
  let _ := h.manifold
  have hc : ContMDiffOn 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) ∞ (D (h.idx p)).symm (D (h.idx p)).target := by
    rw [← h.idx_eq]
    exact contMDiffOn_chart_symm
  exact (hc.contMDiffAt ((D (h.idx p)).open_target.mem_nhds
    (h.metric.2.1 _ _))).comp x (modelEquiv.symm.contDiff.contMDiff _)

theorem smooth (p : M) {ρ : M → ℝ} (hr : ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,ℝ) ∞ ρ) :
    ContDiff ℝ ∞ (ϕ D (h.idx p) ρ) :=
  contDiff_iff_contDiffAt.mpr fun x => ((hr _).comp x (chart_bw h p x)).contDiffAt

include h in
theorem compact (i : J) {ρ : M → ℝ} (sub : tsupport ρ ⊆ (D i).source) :
    HasCompactSupport (ϕ D i ρ) := by
  let _ := h.compact
  have hc := (isClosed_tsupport ρ).isCompact.image_of_continuousOn
    ((Vol.chart D i).continuousOn.mono (show tsupport ρ ⊆ (Vol.chart D i).source by simpa using sub))
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro x hx
  exact ⟨_,subset_closure (show (Vol.chart D i).symm x ∈ Function.support ρ from hx),
    (Vol.chart D i).right_inv (all_target h i x)⟩

theorem finite :
    ∃ s : Finset M, ∃ ρ : SmoothPartitionOfUnity s 𝓘(ℝ,Coord) M univ,
      ∀ j, tsupport (ρ j) ⊆ (D (h.idx j.val)).source := by
  let _ := h.t2
  let _ := h.compact
  let _ := h.manifold
  let U (x : M) := (D (h.idx x)).source
  have ho (x) : IsOpen (U x) := (D _).open_source
  have cover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,h.idx_mem x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho cover
  refine ⟨s,SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Coord) isClosed_univ
    (fun j : s => U j.val) (fun j => ho j.val) ?_⟩
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨q,hx⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨⟨p,q⟩,hx⟩

end Part
end Extremal
#print axioms Extremal.Part.finite

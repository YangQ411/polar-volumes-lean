import Extremal.PartitionBase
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


def CompatibleField (D : J → OpenPartialHomeomorph M Coord) (Z : J → Domain → Domain) :=
  ∀ i j x, (Vol.chart D i).symm x ∈ (D j).source →
    fderiv ℝ ((Vol.chart D j) ∘ (Vol.chart D i).symm) x (Z i x) =
      Z j ((Vol.chart D j) ((Vol.chart D i).symm x))

namespace Part
variable (h : Link k D g ξ η a b ν) {Z : J → Domain → Domain} {A : M → ℝ}

theorem compare (law : CompatibleField D Z) (p q : M)
    {ρ : M → ℝ} (hr : ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,ℝ) ∞ ρ) (sub : tsupport ρ ⊆ (D (h.idx p)).source)
    (y : M) (hy : y ∈ (D (h.idx q)).source) :
    localTerm D Z A (h.idx p) (ϕ D (h.idx p) ρ) y = ρ y * A y +
      fderiv ℝ (ϕ D (h.idx q) ρ) (Vol.chart D (h.idx q) y)
        (Z (h.idx q) (Vol.chart D (h.idx q) y)) := by
  let e := Vol.chart D (h.idx q)
  let d := Vol.chart D (h.idx p)
  let x := e y
  have hm : y ∈ e.source := by simpa [e] using hy
  have ex : e.symm x = y := e.left_inv hm
  have ce : ContinuousAt e.symm x := e.symm.continuousAt (all_target h _ _)
  unfold localTerm
  by_cases hp : y ∈ (D (h.idx p)).source
  · rw [ite_eq_left hp,show ϕ D (h.idx p) ρ (Vol.chart D (h.idx p) y) = ρ y from
        congrArg ρ (d.left_inv (by simpa [d] using hp))]
    have me : e.symm x ∈ d.source := by rw [ex]; simpa [d] using hp
    have mj : e.symm x ∈ (D (h.idx p)).source := by rwa [ex]
    have germ : ϕ D (h.idx q) ρ =ᶠ[𝓝 x] (ϕ D (h.idx p) ρ) ∘ d ∘ e.symm := by
      filter_upwards [ce (d.open_source.mem_nhds me)] with u hu
      exact congrArg ρ (d.left_inv hu).symm
    have hd := ((chart_fw h p mj).comp x (chart_bw h q x)).contDiffAt
    have chain : DifferentiableAt ℝ (d ∘ e.symm) x := hd.differentiableAt (by simp)
    have hv : fderiv ℝ (d ∘ e.symm) x (Z (h.idx q) x) = Z (h.idx p) (d (e.symm x)) :=
      law _ _ _ mj
    congr 1
    change fderiv ℝ (ϕ D (h.idx p) ρ) (d y) (Z (h.idx p) (d y)) =
      fderiv ℝ (ϕ D (h.idx q) ρ) x (Z (h.idx q) x)
    rw [germ.fderiv_eq,fderiv_comp x ((smooth h p hr).differentiable (by simp) _) chain,
      ContinuousLinearMap.comp_apply,hv,Function.comp_apply,ex]
  · rw [ite_eq_right hp]
    have zero : ρ =ᶠ[𝓝 y] (fun _ => (0:ℝ)) := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds
        (show y ∉ tsupport ρ from fun hh => hp (sub hh))] with u hu
      exact not_not.mp fun ne => hu (subset_closure (show u ∈ Function.support ρ from ne))
    have germ : ϕ D (h.idx q) ρ =ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
      (show Tendsto e.symm (𝓝 x) (𝓝 y) by simpa only [ex] using (show Tendsto e.symm (𝓝 x) (𝓝 (e.symm x)) from ce)).eventually zero
    change (0:ℝ) = ρ y * A y + fderiv ℝ (ϕ D (h.idx q) ρ) x (Z (h.idx q) x)
    rw [zero.eq_of_nhds,germ.fderiv_eq]
    simp

theorem continuous_term (law : CompatibleField D Z) (hZ : ∀ i, Continuous (Z i))
    (ha : Continuous A) (p : M) {ρ : M → ℝ} (hr : ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,ℝ) ∞ ρ)
    (sub : tsupport ρ ⊆ (D (h.idx p)).source) :
    Continuous (localTerm D Z A (h.idx p) (ϕ D (h.idx p) ρ)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let i := h.idx q
  have cm : ContinuousAt (Vol.chart D i) q :=
    (Vol.chart D i).continuousAt (by simpa [i] using h.idx_mem q)
  have cd := ((smooth h q hr).continuous_fderiv (by simp)).clm_apply (hZ i)
  apply ((hr.continuous.mul ha).continuousAt.add (cd.continuousAt.comp cm)).congr
  filter_upwards [(D i).open_source.mem_nhds (h.idx_mem q)] with y hy
  exact (compare h law p q hr sub y hy).symm

end Part
end Extremal
#print axioms Extremal.Part.continuous_term

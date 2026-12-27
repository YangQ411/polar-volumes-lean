import Results.EBanachWeights
import Results.QuadrantDescent
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set Axis
open scoped ContDiff Topology
set_option maxHeartbeats 1250000

/-- Uniform summability of values and first derivatives gives termwise
differentiation also at the boundary of a closed convex domain. -/
theorem series_deriv {U D : Set XY} (hu : IsOpen U) (hc : Convex ℝ U) (hd : closure U = D)
    (f : Node → XY → ℝ) (df : Node → XY → XY →L[ℝ] ℝ)
    {v w : Node → ℝ} (hv : Summable v) (hw : Summable w)
    (hf : ∀ i x, x ∈ D → HasFDerivWithinAt (f i) (df i x) D x)
    (hdf : ∀ i, ContinuousOn (df i) D)
    (hb : ∀ i x, x ∈ D → ‖f i x‖ ≤ v i)
    (hdb : ∀ i x, x ∈ D → ‖df i x‖ ≤ w i) {x : XY} (hx : x ∈ D) :
    HasFDerivWithinAt (fun y => ∑' i, f i y) (∑' i, df i x) D x := by
  subst D
  have hF : ContinuousOn (fun y => ∑' i, f i y) (closure U) :=
    continuousOn_tsum (fun i y hy => (hf i y hy).continuousWithinAt) hv hb
  have hD : ContinuousOn (fun y => ∑' i, df i y) (closure U) :=
    continuousOn_tsum hdf hw hdb
  have h (y : XY) (hy : y ∈ U) :
      HasFDerivAt (fun z => ∑' i, f i z) (∑' i, df i y) y :=
    hasFDerivAt_tsum_of_isPreconnected hw hu hc.isPreconnected
      (fun i z hz => (hf i z (subset_closure hz)).hasFDerivAt
        (Filter.mem_of_superset (hu.mem_nhds hz) subset_closure))
      (fun i z hz => hdb i z (subset_closure hz)) hy
      (Summable.of_norm_bounded hv (fun i => hb i y (subset_closure hy))) hy
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) hc hu
    (fun y hy => (hF y hy).mono subset_closure)
  exact ((hD x hx).mono subset_closure).congr'
    (eventually_nhdsWithin_of_forall fun y hy => (h y hy).fderiv.symm)

def vanishes (D : Set XY) {E : Type} [Zero E] (f : XY → E) :=
  ∃ R : ℝ, ∀ x ∈ D, R < ‖x‖ → f x = 0

theorem vanishes.bound {D : Set XY} {E : Type} [NormedAddCommGroup E]
    {f : XY → E} (h : vanishes D f) (hd : IsClosed D) (hf : ContinuousOn f D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, ‖f x‖ ≤ M := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:XY) R).inter_right hd).exists_bound_of_continuousOn
    (hf.mono inter_subset_right)
  refine ⟨max M 0,le_max_right _ _,fun x hx => ?_⟩
  by_cases hy : R < ‖x‖
  · rw [hR x hx hy,norm_zero]
    exact le_max_right _ _
  · exact (hM x ⟨by simpa [Metric.mem_closedBall] using le_of_not_gt hy,hx⟩).trans
      (le_max_left _ _)

theorem vanishes.deriv {D : Set XY} {f : XY → ℝ} (h : vanishes D f) :
    vanishes D (fderivWithin ℝ f D) := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,fun x hx h => ?_⟩
  have he : f =ᶠ[𝓝[D] x] Function.const XY (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.tendsto.eventually
        (lt_mem_nhds h))] with z hz hz'
    exact hR z hz hz'
  rw [he.fderivWithin_eq_of_mem hx,fderivWithin_const]
  rfl

#print axioms series_deriv
#print axioms vanishes.deriv
end PolarVolumes.LocalLift.Seeley

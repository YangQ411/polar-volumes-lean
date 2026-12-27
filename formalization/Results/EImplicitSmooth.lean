import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section
namespace PolarVolumes.Lifted
open Filter ContinuousLinearMap
open scoped Topology ContDiff
variable {H X Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Recenter the implicit equation at each nearby solution. This gives a
single neighborhood of smoothness, including in the infinite order case. -/
theorem smooth_implicit (F : H × X → Y) (h0 : F 0 = 0)
    (hs : ∀ᶠ z in 𝓝 (0 : H × X), ContDiffAt ℝ ∞ F z)
    (hi : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ H X).IsInvertible) :
    ∃ u : H → X, u 0 = 0 ∧ ContinuousAt u 0 ∧
      (∀ᶠ x in 𝓝 (0:H), ContDiffAt ℝ ∞ u x ∧ F (x,u x) = 0) ∧
      ∀ᶠ z in 𝓝 (0:H × X), F z = 0 ↔ u z.1 = z.2 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := hs.self_of_nhds
  let u := h.implicitFunction hn hi
  have hu : u 0 = 0 := h.implicitFunction_apply_self hn hi
  have hc : ContinuousAt u 0 := (h.contDiffAt_implicitFunction hn hi).continuousAt
  have he : ∀ᶠ x in 𝓝 (0:H), F (x,u x) = 0 := by
    rw [← h0]
    exact h.eventually_apply_implicitFunction hn hi
  have hj : ∀ᶠ z in 𝓝 (0:H × X), F z = 0 ↔ u z.1 = z.2 := by
    rw [← h0]
    exact h.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨u,hu,hc,?_,hj⟩
  have hg : Tendsto (fun x => (x,u x)) (𝓝 0) (𝓝 (0:H × X)) := by
    simpa [hu] using! (continuousAt_id.prodMk hc).tendsto
  have hd : ContinuousAt (fun z => fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ H X) 0 :=
    (h.continuousAt_fderiv hn).clm_comp continuousAt_const
  have hv := hd.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem hi)
  filter_upwards [he,hg.eventually hs,hg.eventually hv,hg.eventually (eventually_eventually_nhds.mpr hj)]
    with x hx hxs hxi hjx
  refine ⟨?_,hx⟩
  let v := hxs.implicitFunction hn hxi
  have hvs : ContDiffAt ℝ ∞ v x := hxs.contDiffAt_implicitFunction hn hxi
  have hvx : v x = u x := hxs.implicitFunction_apply_self hn hxi
  have hvv : Tendsto (fun y => (y,v y)) (𝓝 x) (𝓝 (x,u x)) := by
    simpa [hvx] using (continuousAt_id.prodMk hvs.continuousAt).tendsto
  apply hvs.congr_of_eventuallyEq
  filter_upwards [hvv.eventually hjx,hxs.eventually_apply_implicitFunction hn hxi] with y hy hy'
  exact hy.mp (hy'.trans hx)

#print axioms smooth_implicit
end PolarVolumes.Lifted

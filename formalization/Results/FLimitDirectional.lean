import Results.FCalabiField
import Results.TraceMaximum
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 420000

variable {U : Patch}


/-- A maximum in a chart tests the second derivative on every real line. -/
theorem part_nonpos (x : U.dom) (s : Fn U)
    (hm : IsLocalMax (fun z => (fn s z).re) (x:Z4)) (v : Z4) :
    (ev x (part v (part v s))).re ≤ 0 := by
  let line := fun t : ℝ => (x:Z4) + t • v
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (x:Z4)
  have hx : line 0 = (x:Z4) := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 (x:Z4)) := by
    simpa only [hx] using (hl 0).continuousAt.tendsto
  let r := fun (f : Fn U) (t : ℝ) => (fn f (line t)).re
  have hd (f : Fn U) (t : ℝ) (h : line t ∈ U.dom) :
      HasDerivAt (r f) (r (part v f) t) t := by
    have hv := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((real_diff f h).hasFDerivAt.comp_hasDerivAt t (hl t))
    have he : r (part v f) t = (fderiv ℝ (fn f) (line t) v).re :=
      congrArg Complex.re (ev_fn ⟨line t,h⟩ (part v f)).symm
    rw [he]
    exact hv
  have h : IsLocalMax (r s) 0 := by
    filter_upwards [ht.eventually (show ∀ᶠ y in 𝓝 (x:Z4), (fn s y).re ≤ (fn s x).re from hm)]
      with t hh
    simpa only [r,hx] using hh
  have h0 : line 0 ∈ U.dom := hx.symm ▸ x.property
  have h₂ := Gap.Trace.second_nonpos (hd s 0 h0).continuousAt h
  have he : deriv (r s) =ᶠ[𝓝 0] r (part v s) := by
    filter_upwards [ht.eventually (U.op.eventually_mem x.property)] with t h using (hd s t h).deriv
  rw [he.deriv_eq,(hd (part v s) 0 h0).deriv] at h₂
  rw [ev_fn]
  simpa only [r,hx] using h₂

#print axioms part_nonpos
end PolarVolumes.LocalLift.Calabi

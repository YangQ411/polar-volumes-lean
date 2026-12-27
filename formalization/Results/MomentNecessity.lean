import Results.SupportGrowth
import Results.GradientMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace PolarVolumes.Transverse
open Area ConeHessian Set MeasureTheory Filter Topology

namespace Solution
variable {K : Set Plane} (S : Solution (interior K))

theorem supporting : StrictSupport S.ψ S.q :=
  support_of_strict (strict_of_positive S.second S.positive S.differentiable.continuous)
    S.second.grad

theorem injective_q : Function.Injective S.q := by
  intro x y h
  by_contra hn
  have h₁ := S.supporting x y hn
  have h₂ := S.supporting y x (Ne.symm hn)
  rw [h] at h₁
  simp [dot] at h₁ h₂
  linarith

theorem jacobian_q (x : Plane) : (fderiv ℝ S.q x).det = Real.exp (-S.ψ x) := by
  have hm : LinearMap.toMatrix' (fderiv ℝ S.q x).toLinearMap = S.H x := by
    ext i j
    let a : Plane := Pi.single j 1
    have hc : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
    have he := (S.differentiable_q x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
    rw [LinearMap.toMatrix'_apply]
    have e : fderiv ℝ S.q x a i = step (S.H x) a i :=
      (hasDerivAt_pi.mp he i).unique (S.second.hess x a i)
    change fderiv ℝ S.q x a i = _
    rw [e]
    fin_cases j <;> simp [step,dot,a]
  rw [← S.equation,← hm,LinearMap.det_toMatrix']

theorem transfer (hK : Convex ℝ K) (hc : IsCompact K) (g : Plane → ℝ) (hg : Continuous g) :
    Integrable (fun x => Real.exp (-S.ψ x) * g (S.q x)) ∧
    (∫ y in K, g y) = ∫ x, Real.exp (-S.ψ x) * g (S.q x) := by
  have ae : volume.restrict (interior K) = volume.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (hK.addHaar_frontier volume)⟩
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := S.q)
    (f' := fderiv ℝ S.q) volume MeasurableSet.univ
    (fun x _ => (S.differentiable_q x).hasFDerivAt.hasFDerivWithinAt) S.injective_q.injOn g
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := S.q)
    (f' := fderiv ℝ S.q) volume MeasurableSet.univ
    (fun x _ => (S.differentiable_q x).hasFDerivAt.hasFDerivWithinAt) S.injective_q.injOn g
  simp only [image_univ,S.target,IntegrableOn,ae,Measure.restrict_univ,S.jacobian_q,
    abs_of_pos (Real.exp_pos _),smul_eq_mul] at eq hi
  exact ⟨hi.mp (hg.continuousOn.integrableOn_compact hc),eq⟩

include S in
theorem laplace_min (hK : Convex ℝ K) (hc : IsCompact K) (d : Plane) :
    (∫ _ : Plane in K, (1:ℝ)) ≤ ∫ y in K, Real.exp (dot y d) := by
  have h0 := S.transfer hK hc (fun _ => 1) continuous_const
  simp only [mul_one] at h0
  have h1 := S.transfer hK hc (fun y => Real.exp (dot y d)) (by unfold dot; fun_prop)
  rw [h0.2,h1.2,← integral_add_right_eq_self (fun x => Real.exp (-S.ψ x)) (-d)]
  apply integral_mono (h0.1.comp_add_right _) h1.1
  intro x
  dsimp only
  rw [← Real.exp_add,Real.exp_le_exp]
  by_cases h : x = x + -d
  · have e : d = 0 := by simpa [eq_comm] using h
    simp [e,dot]
  have h' := S.supporting x _ h
  rw [add_sub_cancel_left,show dot (S.q x) (-d) = -dot (S.q x) d by simp [dot]; ring] at h'
  linarith

include S in
theorem zero_moment (hK : Convex ℝ K) (hc : IsCompact K) (i : Fin 2) :
    (∫ y in K, y i) = 0 := by
  let g : ℝ → Plane → ℝ := fun t y => Real.exp (t * y i)
  let g' : ℝ → Plane → ℝ := fun t y => g t y * y i
  have hm : IsLocalMin (fun t => ∫ y in K, g t y) 0 := by
    filter_upwards with t
    have h := S.laplace_min hK hc (t • (Pi.single i 1 : Plane))
    fin_cases i <;> simpa [g,dot,Pi.single_apply,mul_comm] using h
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod hc).exists_bound_of_continuousOn
    (f := fun p => g' p.1 p.2) (by unfold g' g; fun_prop)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := g) (F' := g') (x₀ := 0) (bound := fun _ => B)
    (Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall (fun t => (show Continuous (g t) by unfold g; fun_prop).aestronglyMeasurable))
    ((show Continuous (g 0) by unfold g; fun_prop).continuousOn.integrableOn_compact hc)
    (show Continuous (g' 0) by unfold g' g; fun_prop).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hc.measurableSet] with a ha t ht; exact hB (t,a) ⟨ht,ha⟩)
    (continuous_const.continuousOn.integrableOn_compact hc)
    (by
      filter_upwards with y t _
      simpa [g',g] using ((hasDerivAt_id' t).mul_const (y i)).exp)
  simpa [g',g] using hm.hasDerivAt_eq_zero hd.2

end Solution

open GoodCone ReebSlice Comparison
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι) (v : ι → Vec)
    (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hv

theorem minimum_of_solution (z : Plane) (hz : z ∈ interior F.body)
    (S : Solution (interior (body v z))) :
    IsMinOn F.polarArea (interior F.body) z := by
  have he (i : Fin 2) : (∫ y in F.translatedPolar z, y i) = 0 := by
    have h := S.zero_moment (convex F v hv z) (compact F v hv z hz) i
    rw [rescale F v hv z] at h
    have e := Measure.setIntegral_comp_smul (volume : Measure Plane) (fun y => y i)
      (F.translatedPolar z) (show -(1/3:ℝ) ≠ 0 by norm_num)
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,h,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  exact (PolarMoment.coordinate_minimum_iff F z hz).mpr ⟨he 0,he 1⟩

theorem identify (z : Plane) (hz : z ∈ interior F.body)
    (S : Solution (interior (body v z))) (w : Plane) {r d : ℕ} {o : Set Flow.T₃}
    (h : Statement F w r d o) : z = w := by
  have hm := minimum_of_solution F v hv z hz S
  apply (h.2.1 z (interior_subset hz)).2.mp
  apply le_antisymm (h.2.1 z (interior_subset hz)).1
  have hle : F.polarArea z ≤ F.polarArea w := hm h.1
  rw [Truncation.metric_eq,Truncation.metric_eq,
    Truncation.cone_measure F z (interior_subset hz) _ (by norm_num),
    Truncation.cone_measure F w (interior_subset h.1) _ (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (ENNReal.toReal_le_toReal (Truncation.polar_finite F z hz).ne
    (Truncation.polar_finite F w h.1).ne).mp hle

omit hv in
theorem solution_P (z : Plane) (hz : z ∈ interior PentagonGeometry.fan.body)
    (S : Solution (interior (body PentagonToric.ray z))) :
    Statement PentagonGeometry.fan z 3 11 univ ∧ Minimizes PentagonToric.ray (direction z) := by
  obtain ⟨w,h,hw⟩ := ReebSlice.pentagon
  rw [identify _ _ GoodCone.Pentagon.dual_eq z hz S w h]
  exact ⟨h,hw⟩

omit hv in
theorem solution_H (z : Plane) (hz : z ∈ interior HexagonFan.fan.body)
    (S : Solution (interior (body HexagonToric.ray z))) :
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧ z = ![1,3*t] ∧
      Statement HexagonFan.fan z 2 3 Flow.diagonal ∧ Minimizes HexagonToric.ray ![3,9*t,3] := by
  obtain ⟨t,ht,he,h,hw⟩ := ReebSlice.hexagon
  rw [identify _ _ GoodCone.Hexagon.dual_eq z hz S _ h]
  exact ⟨t,ht,he,rfl,h,hw⟩

#print axioms Solution.zero_moment
#print axioms minimum_of_solution
#print axioms solution_P
#print axioms solution_H

end PolarVolumes.Transverse

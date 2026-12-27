import Results.PlusAll
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
namespace PolarVolumes.Plus
open Area Analytic.LinkIntegral
open scoped Topology
set_option maxHeartbeats 4000000

namespace Quadratic
theorem combined (x y : ℝ) (h : slacksPositive x y) :
    2 * rationalArea x y = (2*(2*x-y+4)) / ((1+x)*(1-x+2*y)*(1-x-y)*(1+x-y)) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [rationalArea,slacks] at h0 h1 h2 h3 ⊢
  field_simp
  ring

theorem stationaryAt {p : Plane} (hp : PolarMinimum fan p) :
    HasFDerivAt (fun z : Plane => 2 * rationalArea (z 0) (z 1) / 27)
      (0 : Plane →L[ℝ] ℝ) p := by
  have h := (inside _).mp hp.1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  let F := fun z : Plane => 2 * rationalArea (z 0) (z 1) / 27
  have localMin : IsLocalMin F p := by
    filter_upwards [isOpen_interior.mem_nhds hp.1] with w hw
    have a := (hp.2 w hw).1
    rw [formula p hp.1, formula w hw] at a
    change 2 * rationalArea (p 0) (p 1) / 27 ≤ 2 * rationalArea (w 0) (w 1) / 27
    linarith
  have hd : DifferentiableAt ℝ F p := by
    unfold F
    norm_num [rationalArea,slacks] at h0 h1 h2 h3 ⊢
    fun_prop (disch := positivity)
  simpa only [localMin.hasFDerivAt_eq_zero hd.hasFDerivAt] using hd.hasFDerivAt

theorem bothDerivatives :
    HasFDerivAt (fun z : Plane => 2 * rationalArea (z 0) (z 1) / 27)
      (0 : Plane →L[ℝ] ℝ) center :=
  stationaryAt ⟨polarMinimum.1,polarMinimum.2.2.1⟩
#print axioms combined
#print axioms bothDerivatives
end Quadratic

namespace Octic
theorem join_terms {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) :
    2 * ((1/(e*a)+3/(a*b)+3/(b*c)+2/(c*d)+1/(d*e))/2) =
      (b*c*d+3*c*d*e+3*a*d*e+2*a*b*e+a*b*c)/(a*b*c*d*e) := by
  field_simp
theorem combined (x y : ℝ) (h : slacksPositive x y) :
    2 * rationalArea x y = (-x^2+2*x*y-y^2+20*x-2*y+26) / ((1-x+y)*(1-4*x+y)*(2+x-y)*(2+3*x-y)*(1+x)) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  change 0 < 1-x+y at h0
  change 0 < 1-4*x+y at h1
  change 0 < 2+x-y at h2
  change 0 < 2+3*x-y at h3
  change 0 < 1+x at h4
  change 2 * ((1/((1+x)*(1-x+y)) + 3/((1-x+y)*(1-4*x+y)) +
    3/((1-4*x+y)*(2+x-y)) + 2/((2+x-y)*(2+3*x-y)) + 1/((2+3*x-y)*(1+x)))/2) = _
  rw [join_terms h0 h1 h2 h3 h4]
  congr 1
  ring

theorem stationaryAt {p : Plane} (hp : PolarMinimum fan p) :
    HasFDerivAt (fun z : Plane => 2 * rationalArea (z 0) (z 1) / 27)
      (0 : Plane →L[ℝ] ℝ) p := by
  have h := (inside _).mp hp.1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  let F := fun z : Plane => 2 * rationalArea (z 0) (z 1) / 27
  have localMin : IsLocalMin F p := by
    filter_upwards [isOpen_interior.mem_nhds hp.1] with w hw
    have a := (hp.2 w hw).1
    rw [formula p hp.1, formula w hw] at a
    change 2 * rationalArea (p 0) (p 1) / 27 ≤ 2 * rationalArea (w 0) (w 1) / 27
    linarith
  have hd : DifferentiableAt ℝ F p := by
    unfold F
    norm_num [rationalArea,slacks] at h0 h1 h2 h3 h4 ⊢
    fun_prop (disch := positivity)
  simpa only [localMin.hasFDerivAt_eq_zero hd.hasFDerivAt] using hd.hasFDerivAt

theorem bothDerivatives (x : ℝ) (hi : x ∈ interval) (hx : elim x = 0) :
    HasFDerivAt (fun z : Plane => 2 * rationalArea (z 0) (z 1) / 27)
      (0 : Plane →L[ℝ] ℝ) (center x) :=
  stationaryAt (at_root x hi hx).1
#print axioms combined
#print axioms bothDerivatives
end Octic

end PolarVolumes.Plus

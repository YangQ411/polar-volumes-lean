import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace PolarVolumes.LocalLift.Axis
open Filter Set Topology MeasureTheory
open scoped ContDiff

def step (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, 2 * deriv (deriv f) (r*t)

def descend (f : ℝ → ℝ) (x : ℝ) : ℝ := f (2 * Real.sqrt x)

variable {f : ℝ → ℝ}

lemma step_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (step f) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 2 * deriv (deriv f) (p.1*p.2)) :=
    contDiff_const.mul ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.comp
      (contDiff_fst.mul contDiff_snd))
  exact h.parametric_intervalIntegral

lemma radial_odd (he : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have h := deriv_comp_neg f x
  rw [show (fun t => f (-t)) = f from funext he] at h
  linarith

lemma step_even (he : ∀ x, f (-x) = f x) (r : ℝ) : step f (-r) = step f r := by
  have h (x : ℝ) : deriv (deriv f) (-x) = deriv (deriv f) x := by
    have e := deriv_comp_neg (deriv f) x
    rw [show (fun t => deriv f (-t)) = fun t => -deriv f t from funext (radial_odd he),
        deriv.fun_neg] at e
    linarith
  simp only [step,neg_mul,h]

lemma step_mul (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) (r : ℝ) :
    r * step f r = 2 * deriv f r := by
  have h := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2
  have z := radial_odd he 0
  rw [neg_zero] at z
  have hd : deriv f 0 = 0 := by linarith
  unfold step
  rw [← intervalIntegral.integral_const_mul]
  have hi : Continuous (fun t => r * (2 * deriv (deriv f) (r*t))) :=
    continuous_const.mul (continuous_const.mul (h.2.continuous.comp (continuous_const.mul continuous_id)))
  have ed (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => 2 * deriv f (r*t)) (r * (2 * deriv (deriv f) (r*t))) t := by
    rw [show r * (2 * deriv (deriv f) (r*t)) = 2 * (deriv (deriv f) (r*t)*r) by ring]
    exact ((h.1 (r*t)).hasDerivAt.comp t (hasDerivAt_const_mul r)).const_mul 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ed (hi.intervalIntegrable _ _)]
  simp [hd]

lemma descend_cont (hf : ContDiff ℝ ∞ f) : Continuous (descend f) :=
  hf.continuous.comp (continuous_const.mul Real.continuous_sqrt)

lemma descend_pos (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (descend f) (descend (step f) x) x := by
  have h := ((contDiff_infty_iff_deriv.mp hf).1 (2 * Real.sqrt x)).hasDerivAt.comp x
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
  have e : deriv f (2 * Real.sqrt x) * (2 * (1 / (2 * Real.sqrt x))) =
      step f (2 * Real.sqrt x) := by
    have hpos := Real.sqrt_pos.2 hx
    field_simp
    linarith [step_mul hf he (2 * Real.sqrt x)]
  rw [e] at h
  exact h

lemma descend_derivative (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
    HasDerivWithinAt (descend f) (descend (step f) x) (Ici 0) x := by
  rcases (mem_Ici.mp hx).eq_or_lt with e | e
  · subst x
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0:ℝ))
    · exact fun y hy => (descend_pos hf he hy).differentiableAt.differentiableWithinAt
    · exact (descend_cont hf).continuousWithinAt
    · exact self_mem_nhdsWithin
    exact ((descend_cont (step_smooth hf)).continuousWithinAt (x := 0) (s := Ioi 0)).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (descend_pos hf he hy).deriv.symm)
  exact (descend_pos hf he e).hasDerivWithinAt

theorem descend_smooth (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) :
    ContDiffOn ℝ ∞ (descend f) (Ici 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using (descend_cont hf).continuousOn (s := Ici 0)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun x hx => (descend_derivative hf he x hx).differentiableWithinAt,by simp,?_⟩
    exact (ih (step_smooth hf) (step_even he)).congr fun x hx =>
      (descend_derivative hf he x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)

theorem descend_value (he : ∀ x, f (-x) = f x) (s : ℝ) :
    descend f (s^2 / 4) = f s := by
  have e : 2 * Real.sqrt (s^2 / 4) = |s| := by
    rw [Real.sqrt_div (sq_nonneg s),Real.sqrt_sq_eq_abs,show Real.sqrt 4 = 2 by exact (congrArg Real.sqrt (show (4:ℝ) = 2^2 by norm_num)).trans (Real.sqrt_sq (by norm_num))]
    ring
  unfold descend
  rw [e]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,he]

#print axioms descend_smooth
#print axioms descend_value

end PolarVolumes.LocalLift.Axis

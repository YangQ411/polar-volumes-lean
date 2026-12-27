import TubeLink
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Two-variable smooth normalization by integration along a single normal
axis at a time. The other axis, including its zero, remains a parameter. -/
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace P5
open P4
def axis (i : Bool) (v : D) := if i then v.2.1 else v.2.2
def insert (i : Bool) (z : ℂ) : D := if i then (0,z,0) else (0,0,z)
def path (i : Bool) (v : D) (t : ℝ) : D :=
  if i then (v.1,t • v.2.1,v.2.2) else (v.1,v.2.1,t • v.2.2)
def factor (i : Bool) (b : D → ℝ) (v : D) : ℝ :=
  2 * ∫ t in (0:ℝ)..1, t * b (path i v t)

theorem path_mem (i : Bool) {v : D} {r : ℝ} (hv : v ∈ Metric.ball P4.center r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path i v t ∈ Metric.ball P4.center r := by
  simp only [Metric.mem_ball, P4.center, Prod.dist_eq, Prod.norm_def,
    dist_zero_right,max_lt_iff] at hv ⊢
  have mul (z : ℂ) (hz : ‖z‖ < r) : ‖t • z‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
  cases i
  · exact ⟨hv.1,hv.2.1,mul _ hv.2.2⟩
  · exact ⟨hv.1,mul _ hv.2.1,hv.2.2⟩

theorem factor_smooth (i : Bool) {r : ℝ} {b : D → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Metric.ball P4.center r)) :
    ContDiffOn ℝ ∞ (factor i b) (Metric.ball P4.center r) := by
  let F := fun (v : D) (t : ℝ) => t * b (path i v t)
  have hd : ContDiff ℝ ∞ (fun p : D × ℝ => path i p.1 p.2) := by
    cases i <;> unfold path <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have h : ContDiffOn ℝ ∞ F.uncurry (Metric.ball P4.center r ×ˢ uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact contDiffOn_snd.mul (hb.comp hd.contDiffOn fun _ hx => path_mem i hx.1 hx.2)
  exact contDiffOn_const.mul (h.parametric_intervalIntegral Metric.isOpen_ball)

theorem factor_rot (i : Bool) {r : ℝ} {b : D → ℝ}
    (h : ∀ h v, v ∈ Metric.ball P4.center r → b (rot h v) = b v)
    (g : Circle × Circle) (v : D) (hv : v ∈ Metric.ball P4.center r) :
    factor i b (rot g v) = factor i b v := by
  unfold factor
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have e : path i (rot g v) t = rot g (path i v t) := by
    cases i <;> simp [path, rot, mul_left_comm]
  dsimp only
  rw [e,h _ _ (path_mem i hv ht)]

theorem path_deriv (i : Bool) (v : D) (t : ℝ) :
    HasDerivAt (path i v) (insert i (axis i v)) t := by
  have hd (z : ℂ) : HasDerivAt (fun s : ℝ => s • z) z t := by
    simpa using (hasDerivAt_id' t).smul_const z
  cases i
  · exact (hasDerivAt_const t v.1).prodMk ((hasDerivAt_const t v.2.1).prodMk (hd v.2.2))
  · exact (hasDerivAt_const t v.1).prodMk ((hd v.2.1).prodMk (hasDerivAt_const t v.2.2))

theorem factor_eq (i : Bool) {r : ℝ} {b m : D → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Metric.ball P4.center r))
    (pos : ∀ v ∈ Metric.ball P4.center r, 0 < b v)
    (dm : DifferentiableOn ℝ m (Metric.ball P4.center r))
    (zero : ∀ v ∈ Metric.ball P4.center r, axis i v = 0 → m v = 0)
    (ham : ∀ v ∈ Metric.ball P4.center r, ∀ z : ℂ,
       fderiv ℝ m v (insert i z) = b v * ((axis i v).re * z.re + (axis i v).im * z.im))
    (v : D) (hv : v ∈ Metric.ball P4.center r) :
    0 < factor i b v ∧ m v = factor i b v * (‖axis i v‖^2 / 2) := by
  let g := fun t : ℝ => t * b (path i v t)
  have cg : ContinuousOn g (Icc (0:ℝ) 1) := continuousOn_id.mul
    (hb.continuousOn.comp (fun t _ => (path_deriv i v t).continuousAt.continuousWithinAt)
      (fun _ ht => path_mem i hv ht))
  have pg : 0 < ∫ t in (0:ℝ)..1, g t := by
    apply intervalIntegral.integral_pos zero_lt_one cg
    · exact fun t ht => mul_nonneg ht.1.le (pos _ (path_mem i hv ⟨ht.1.le,ht.2⟩)).le
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,mul_pos zero_lt_one
        (pos _ (path_mem i hv ⟨zero_le_one,le_rfl⟩))⟩
  let q := ‖axis i v‖^2
  have deriv (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => m (path i v s)) (g t * q) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := path_mem i hv ht
    have da := dm.differentiableAt (Metric.isOpen_ball.mem_nhds h)
    have e : g t * q = fderiv ℝ m (path i v t) (insert i (axis i v)) := by
      rw [ham _ h, show axis i (path i v t) = t • axis i v by cases i <;> rfl]
      simp only [g,q,Complex.sq_norm,Complex.normSq_apply,Complex.smul_re,
        Complex.smul_im,smul_eq_mul]
      ring
    rw [e]
    exact da.hasFDerivAt.comp_hasDerivAt t (path_deriv i v t)
  have integ : IntervalIntegrable (fun t => g t * q) volume 0 1 :=
    (cg.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv integ
  have z := zero _ (path_mem i hv (left_mem_Icc.mpr zero_le_one))
    (by cases i <;> simp [path,axis])
  rw [intervalIntegral.integral_mul_const, z, sub_zero,
    show path i v 1 = v by cases i <;> simp [path]] at eq
  refine ⟨mul_pos two_pos pg,?_⟩
  change m v = 2 * (∫ t in (0:ℝ)..1, g t) * (q/2)
  rw [← eq];ring

#check factor_smooth
#print axioms factor_smooth
#check factor_eq
#print axioms factor_eq
end P5

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace PolarVolumes.TraceRef
open Finset
variable {ι J : Type} [Fintype ι] [Fintype J]

def moment (w x : ι → ℝ) := ∑ i, w i * (x i)^2

def mixed (w x y : ι → ℝ) (i : ι) := w i * x i * y i

def row (R : ι → ι → ℝ) (b : ι → ℝ) (i : ι) := ∑ j, R i j * b j

def form (R : ι → ι → ℝ) (a b : ι → ℝ) := ∑ i, a i * row R b i

lemma form_abs (R : ι → ι → ℝ) {C : ℝ} (hr : ∀ i j, |R i j| ≤ C) (a b : ι → ℝ) :
    |form R a b| ≤ C * (∑ i, |a i|) * ∑ j, |b j| := by
  unfold form row
  rw [mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, C * |a i| * |b j| := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro j _
      rw [abs_mul,abs_mul,← mul_assoc,mul_comm |a i|]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr i j) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by rw [sum_comm]; simp only [sum_mul,mul_sum]

lemma mixed_abs_sq (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, |mixed w x y i|)^2 ≤ moment w x * moment w y := by
  let a := fun i => Real.sqrt (w i) * |x i|
  let b := fun i => Real.sqrt (w i) * |y i|
  have e (i : ι) : |mixed w x y i| = a i * b i := by
    simp only [mixed,abs_mul,abs_of_nonneg (hw i),a,b]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i),mul_assoc]
  simp_rw [e]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ a b
  simpa only [moment,a,b,mul_pow,Real.sq_sqrt (hw _),sq_abs] using h

lemma mixed_diag (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, |mixed w x x i| = moment w x := by
  unfold mixed moment
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,← sq,abs_of_nonneg (mul_nonneg (hw _) (sq_nonneg _))]

theorem residual_bound (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (R : ι → ι → ℝ) {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i j, |R i j| ≤ C) :
    |form R (mixed w x y) (mixed w x y) + form R (mixed w x x) (mixed w y y)| ≤
      2 * C * moment w x * moment w y := by
  have h := form_abs R hr (mixed w x y) (mixed w x y)
  rw [mul_assoc,← sq] at h
  have a := h.trans (mul_le_mul_of_nonneg_left (mixed_abs_sq w x y hw) hc)
  have b := form_abs R hr (mixed w x x) (mixed w y y)
  rw [mixed_diag _ _ hw,mixed_diag _ _ hw] at b
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

def cubic (w x y : ι → ℝ) := ∑ i, w i * x i ^ 2 * y i

def fourth (w x y : ι → ℝ) := ∑ i, w i * x i ^ 2 * y i ^ 2

lemma cubic_deriv {w x y : ℝ → ι → ℝ} {t : ℝ} (R : ι → ι → ℝ)
    (hw : ∀ i, HasDerivAt (fun r => w r i) (w t i * y t i) t)
    (hx : ∀ i, HasDerivAt (fun r => x r i) (-row R (mixed (w t) (x t) (y t)) i) t)
    (hy : ∀ i, HasDerivAt (fun r => y r i) (-row R (mixed (w t) (y t) (y t)) i) t) :
    HasDerivAt (fun r => cubic (w r) (x r) (y r))
      (fourth (w t) (x t) (y t) - 2 * form R (mixed (w t) (x t) (y t)) (mixed (w t) (x t) (y t))
        - form R (mixed (w t) (x t) (x t)) (mixed (w t) (y t) (y t))) t := by
  unfold cubic fourth form
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hw i).mul ((hx i).pow 2)).mul (hy i) using 1
  simp only [mixed,Pi.mul_apply,Pi.pow_apply]
  ring

def dotSum (a b : ι → ℝ) := ∑ i, a i * b i
def kernel (d : J → ℝ) (P : J → ι → ℝ) (i l : ι) := ∑ j, (P j i * P j l) / d j

theorem kernel_square (d : J → ℝ) (P : J → ι → ℝ) (a : ι → ℝ) :
    form (kernel d P) a a = ∑ j, (dotSum (P j) a)^2 / d j := by
  have e (i : ι) :
      row (kernel d P) a i = ∑ j, P j i * dotSum (P j) a / d j := by
    unfold row kernel dotSum
    simp only [div_eq_mul_inv,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring
  unfold form
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sq]
  conv_rhs => lhs; lhs; unfold dotSum
  rw [sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

def residual [DecidableEq ι] (w : ι → ℝ) (d : J → ℝ) (P : J → ι → ℝ) (i l : ι) :=
  (if i = l then (w i)⁻¹ else 0) - kernel d P i l

lemma row_residual [DecidableEq ι] (w x y : ι → ℝ) (hw : ∀ i, 0 < w i)
    (d : J → ℝ) (P : J → ι → ℝ) (i : ι) :
    row (residual w d P) (mixed w x y) i =
      x i * y i - row (kernel d P) (mixed w x y) i := by
  unfold row residual
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  unfold mixed
  have hn := (hw i).ne'
  field_simp

lemma fourth_split [DecidableEq ι] (w x y : ι → ℝ) (hw : ∀ i, 0 < w i)
    (d : J → ℝ) (P : J → ι → ℝ) :
    form (residual w d P) (mixed w x y) (mixed w x y) =
      fourth w x y - ∑ j, (dotSum (P j) (mixed w x y))^2 / d j := by
  rw [← kernel_square]
  unfold form fourth
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [row_residual w x y hw d P i]
  unfold mixed
  ring

lemma normalized_deriv [DecidableEq ι] {w b : ℝ → ι → ℝ} {y : ι → ℝ} {t : ℝ}
    (hw : ∀ i, 0 < w t i) (d : J → ℝ) (P : J → ι → ℝ)
    (h' : ∀ i, HasDerivAt (fun r => w r i) (w t i * y i) t)
    (hb : ∀ i, HasDerivAt (fun r => b r i)
      (w t i * row (kernel d P) (mixed (w t) (b t / w t) y) i) t) (i : ι) :
    HasDerivAt (fun r => (b r / w r) i)
      (-row (residual (w t) d P) (mixed (w t) (b t / w t) y) i) t := by
  rw [row_residual _ _ _ hw d P i]
  have hn := (hw i).ne'
  convert (hb i).div (h' i) hn using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem reference_cancellation [DecidableEq ι] {w x y : ℝ → ι → ℝ} {t : ℝ}
    (d : J → ℝ) (P : J → ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hpos : ∀ i, 0 < w t i)
    (hr : ∀ i j, |residual (w t) d P i j| ≤ C)
    (hw : ∀ i, HasDerivAt (fun r => w r i) (w t i * y t i) t)
    (hx : ∀ i, HasDerivAt (fun r => x r i)
      (-row (residual (w t) d P) (mixed (w t) (x t) (y t)) i) t)
    (hy : ∀ i, HasDerivAt (fun r => y r i)
      (-row (residual (w t) d P) (mixed (w t) (y t) (y t)) i) t) :
    |deriv (fun r => cubic (w r) (x r) (y r)) t -
      ∑ j, (dotSum (P j) (mixed (w t) (x t) (y t)))^2 / d j| ≤
      2 * C * moment (w t) (x t) * moment (w t) (y t) := by
  let R := residual (w t) d P
  have b := residual_bound (w t) (x t) (y t) (fun i => (hpos i).le) R hc hr
  rw [(cubic_deriv R hw hx hy).deriv]
  have e := fourth_split (w t) (x t) (y t) hpos d P
  rw [abs_le] at b ⊢
  change form R _ _ = _ at e
  constructor <;> linarith

#print axioms normalized_deriv
#print axioms reference_cancellation
end PolarVolumes.TraceRef

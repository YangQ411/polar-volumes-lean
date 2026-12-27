import Results.LiftedBranch
import Results.LiftedProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology Matrix
set_option maxHeartbeats 1500000

structure Block (V : Type) where
  a : V
  d : V
  c : V
  e : V

def matrix (A : Block ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑A.a, (⟨A.c,A.e⟩ : ℂ); (⟨A.c,-A.e⟩ : ℂ), ↑A.d]

def determinant (A : Block ℝ) : ℝ := A.a*A.d - A.c^2 - A.e^2
def plus (A H : Block ℝ) : Block ℝ :=
  ⟨A.a+H.a,A.d+H.d,A.c+H.c,A.e+H.e⟩
def mixed (A H : Block ℝ) : ℝ :=
  A.a*H.d + A.d*H.a - 2*A.c*H.c - 2*A.e*H.e

theorem det_add (A H : Block ℝ) :
    determinant (plus A H) = determinant A + mixed A H + determinant H := by
  simp only [determinant,plus,mixed]
  ring

theorem determinant_eq (A : Block ℝ) :
    (matrix A).det = (determinant A : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> simp [matrix,determinant,sq,Complex.mul_re,Complex.mul_im] <;> ring

theorem matrix_add (A H : Block ℝ) : matrix (plus A H) = matrix A + matrix H := by
  ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [matrix,plus,add_comm]

/-- Strict positivity tested on the real part of the Hermitian quadratic form. -/
def Positive (A : Block ℝ) :=
  ∀ z w : ℂ, z ≠ 0 ∨ w ≠ 0 →
    0 < (star z * (matrix A 0 0 * z + matrix A 0 1 * w) +
          star w * (matrix A 1 0 * z + matrix A 1 1 * w)).re

theorem positive (A : Block ℝ) (ha : 0 < A.a) (hd : 0 < determinant A) : Positive A := by
  intro z w hn
  apply pos_of_mul_pos_right _ ha.le
  have eq : A.a * (star z * (matrix A 0 0 * z + matrix A 0 1 * w) +
          star w * (matrix A 1 0 * z + matrix A 1 1 * w)).re =
      (A.a*z.re + A.c*w.re - A.e*w.im)^2 + (A.a*z.im + A.c*w.im + A.e*w.re)^2 +
      determinant A * (w.re^2+w.im^2) := by
    simp [matrix,determinant,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  have aux (v : ℂ) (hv : v ≠ 0) : 0 < v.re^2 + v.im^2 := by
    by_cases h : v.re = 0
    · have i : v.im ≠ 0 := fun hi => hv (Complex.ext h hi)
      positivity
    positivity
  by_cases h : w = 0
  · have hz := aux z (hn.resolve_right (not_not.mpr h))
    simp only [h,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,sub_zero]
    nlinarith [mul_pos (sq_pos_of_pos ha) hz]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hd (aux w h))

#print axioms positive
#print axioms determinant_eq
end PolarVolumes.OpenPath

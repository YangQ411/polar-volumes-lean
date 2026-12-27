import Fwd.Measure
import Mathlib.Analysis.Calculus.Deriv.Mul
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Matrix
open scoped ENNReal Real Matrix ContDiff
namespace Extremal
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def jac (A B : Matrix ι ι ℝ) :=
  ∑ σ : Equiv.Perm ι, (↑(Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * B (σ i) i

theorem jac_deriv {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det) (jac (A 0) B) 0 := by
  simp only [det_apply',jac]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  exact HasDerivAt.fun_finsetProd (u:=Finset.univ)
    (f:=fun i t => A t (σ i) i) (f':=fun i => B (σ i) i) fun i _ => h _ _

theorem jac_one (B : Matrix ι ι ℝ) : jac 1 B = B.trace := by
  unfold jac
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm ι) (Finset.mem_univ _)]
  · simp [Matrix.trace,Matrix.one_apply,Equiv.Perm.one_apply]
  intro σ _ hn
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,ne,hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! h
    apply hn
    ext j
    change σ j = j
    by_cases h' : j = i
    · subst j
      by_contra hx
      exact hx (σ.injective (h (σ i) hx))
    exact h _ h'
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
  exact Matrix.one_apply_ne hj

def moving (B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := 1 + t • B

@[simp] theorem move0 (B : Matrix ι ι ℝ) : moving B 0 = 1 := by simp [moving]

theorem moving_entry (B : Matrix ι ι ℝ) (i j : ι) :
    HasDerivAt (fun t => moving B t i j) (B i j) 0 := by
  simpa [moving] using (((hasDerivAt_id' (0:ℝ)).mul_const (B i j)).const_add
    ((1 : Matrix ι ι ℝ) i j))

theorem moving_det (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t => (moving B t).det) B.trace 0 := by
  simpa only [move0,jac_one] using jac_deriv (A:=moving B) (moving_entry B)

theorem congruence_deriv (A B : Matrix ι ι ℝ) :
    jac A (Bᵀ * A + A * B) = 2 * A.det * B.trace := by
  let F := fun t => (moving B t)ᵀ * A * moving B t
  have he (i j) : HasDerivAt (fun t => F t i j) ((Bᵀ * A + A * B) i j) 0 := by
    have hh (j) : HasDerivAt (fun t => ((moving B t)ᵀ * A) i j) ((Bᵀ * A) i j) 0 := by
      exact HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ => (moving_entry B l i).mul_const (A l j))
    have hp := HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ => (hh l).fun_mul (moving_entry B l j))
    simp only [move0,transpose_one,one_mul,Finset.sum_add_distrib,← Matrix.mul_apply,Matrix.mul_one] at hp
    exact hp
  have h := jac_deriv (A:=F) he
  have h0 : F 0 = A := by simp [F]
  rw [h0] at h
  have h' := ((moving_det B).mul_const A.det).mul (moving_det B)
  simp only [F,det_mul,det_transpose] at h
  rw [h.unique h']
  simp only [move0,det_one]
  ring
end
end Extremal
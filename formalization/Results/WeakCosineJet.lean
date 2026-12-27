import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace PolarVolumes.Linearization.Cosine
open Filter Finset Set
open scoped Topology RealInnerProductSpace

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A monomial with divided powers. -/
def coeff (n : ℕ) (s : ℝ) : ℝ := s ^ n / (n.factorial : ℝ)

lemma coeff_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (coeff (n+1)) (coeff n s) s := by
  have h := (hasDerivAt_pow (n+1) s).div_const ((n+1).factorial : ℝ)
  convert h using 1
  · rfl
  simp only [coeff, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have hn : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  rw [mul_div_mul_left _ _ hn.ne']

variable (T : V →ₗ[ℝ] V) (j : V →ₗ[ℝ] H) (u : V)

def term (n : ℕ) : V := (-T)^[n] u

lemma term_succ (n : ℕ) : term T u (n+1) = -T (term T u n) := by
  unfold term
  rw [Function.iterate_succ_apply']
  rfl

lemma term_norm (n : ℕ) : ‖j (term T u n)‖ = ‖j (T^[n] u)‖ := by
  have he : term T u n = ((-1 : ℝ)^n) • T^[n] u := by
    induction n with
    | zero => simp [term]
    | succ n ih =>
      rw [term_succ,ih,map_smul,Function.iterate_succ_apply',pow_succ,mul_neg_one,neg_smul]
  rw [he,map_smul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

def cosine (N : ℕ) (s : ℝ) := ∑ n ∈ Finset.range (N+1), coeff (2*n) s • term T u n

def velocity (N : ℕ) (s : ℝ) := ∑ n ∈ Finset.range (N+1), coeff (2*n+1) s • term T u n

def error (N : ℕ) (s : ℝ) := coeff (2*N+1) s • T (term T u N)

lemma velocity_deriv (N : ℕ) (s : ℝ) :
    HasDerivAt (fun r => j (velocity T u N r)) (j (cosine T u N s)) s := by
  induction N with
  | zero =>
    simpa [velocity,cosine] using (coeff_deriv 0 s).smul_const (j (term T u 0))
  | succ N ih =>
    have d := ih.add ((coeff_deriv (2*(N+1)) s).smul_const (j (term T u (N+1))))
    simp only [velocity,cosine,Finset.sum_range_succ _ (N+1),map_add,map_smul]
    exact d

lemma cosine_deriv (N : ℕ) (s : ℝ) :
    HasDerivAt (fun r => j (cosine T u N r))
      (-j (T (velocity T u N s)) + j (error T u N s)) s := by
  induction N with
  | zero =>
    simpa [cosine,velocity,coeff,error] using hasDerivAt_const s (j (term T u 0))
  | succ N ih =>
    have d := ih.add ((coeff_deriv (2*N+1) s).smul_const (j (term T u (N+1))))
    have addcos (r : ℝ) : j (cosine T u (N+1) r) = j (cosine T u N r) +
        coeff (2*N+1+1) r • j (term T u (N+1)) := by
      unfold cosine
      rw [Finset.sum_range_succ _ (N+1),map_add,map_smul,show 2*(N+1)=2*N+1+1 by omega]
    simp_rw [addcos]
    convert d using 1
    unfold velocity error
    rw [Finset.sum_range_succ _ (N+1)]
    simp only [map_add,map_smul,term_succ,map_neg,smul_neg]
    abel

def energy (N : ℕ) (s : ℝ) :=
  ⟪j (cosine T u N s),j (cosine T u N s)⟫ +
  ⟪j (T (velocity T u N s)),j (velocity T u N s)⟫

theorem energy_deriv (hs : ∀ x y, ⟪j (T x),j y⟫ = ⟪j x,j (T y)⟫)
    (N : ℕ) (s : ℝ) :
    HasDerivAt (energy T j u N)
      (2 * ⟪j (cosine T u N s),j (error T u N s)⟫) s := by
  have dc := cosine_deriv T j u N s
  have dv := velocity_deriv T j u N s
  have dt := velocity_deriv T (j.comp T) u N s
  have d := (dc.inner ℝ dc).add (dt.inner ℝ dv)
  convert d using 1
  · rfl
  simp only [LinearMap.comp_apply,inner_add_left,inner_add_right,inner_neg_left,inner_neg_right]
  rw [hs (cosine T u N s),real_inner_comm (j (error T u N s))]
  ring

#print axioms energy_deriv
end PolarVolumes.Linearization.Cosine

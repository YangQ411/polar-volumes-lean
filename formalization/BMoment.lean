import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace P2B
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Chart version of Cartan's formula. γ and U represent the point and vector
transported by the flow at x. Only their first time derivatives enter. -/
theorem hamiltonian (x : V) (α : V → V →L[ℝ] ℝ) (X : V → V)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] V)
    (hA : HasFDerivAt α A x) (hB : HasFDerivAt X B x)
    (γ : ℝ → V) (U : ℝ → V → V)
    (g0 : γ 0 = x) (u0 : ∀ v, U 0 v = v)
    (g' : HasDerivAt γ (X x) 0) (u' : ∀ v, HasDerivAt (fun t => U t v) (B v) 0)
    (inv : ∀ v, ∀ᶠ t in 𝓝 0, α (γ t) (U t v) = α x v) :
    HasFDerivAt (fun y => α y (X y)) (A.flip (X x) - A (X x)) x := by
  have hA' : HasFDerivAt α A (γ 0) := by rwa [g0]
  have heq : (α x).comp B + A.flip (X x) = A.flip (X x) - A (X x) := by
    ext v
    have he := ((hA'.comp_hasDerivAt 0 g').clm_apply (u' v)).unique
      ((hasDerivAt_const (0:ℝ) (α x v)).congr_of_eventuallyEq (inv v))
    change A (X x) (U 0 v) + α (γ 0) (B v) = 0 at he
    rw [u0, g0] at he
    change α x (B v) + A v (X x) = A v (X x) - A (X x) v
    linarith
  rw [← heq]
  exact hA.clm_apply hB

/-- Radial integration on one oriented slice disk, box coordinates fixed.
The contraction equation is supplied on the segment. No normal form for f is assumed. -/
theorem radialMoment (w : ℝ × ℝ) (f A : ℝ × ℝ → ℝ)
    (f0 : f 0 = 0)
    (df : ∀ t ∈ Set.Icc (0:ℝ) 1, DifferentiableAt ℝ f (t • w))
    (ham : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ v : ℝ × ℝ,
      fderiv ℝ f (t • w) v =
        - A (t • w) * ((-(t • w).2) * v.2 - (t • w).1 * v.1))
    (pos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < A (t • w))
    (cont : ContinuousOn (fun t : ℝ => A (t • w)) (Set.Icc 0 1)) :
    let D := 2 * ∫ t in (0:ℝ)..1, t * A (t • w)
    let z := Real.sqrt D • w
    0 < D ∧ f w = (z.1^2 + z.2^2)/2 := by
  let g : ℝ → ℝ := fun t => t * A (t • w)
  have cg : ContinuousOn g (Set.Icc 0 1) := continuousOn_id.mul cont
  have pg : 0 < ∫ t in (0:ℝ)..1, g t := by
    apply intervalIntegral.integral_pos zero_lt_one cg
    · exact fun t ht => mul_nonneg ht.1.le (pos t ⟨ht.1.le, ht.2⟩).le
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, mul_pos zero_lt_one (pos _ ⟨zero_le_one,le_rfl⟩)⟩
  let q := w.1^2 + w.2^2
  have along : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => f (s • w)) (g t * q) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have path : HasDerivAt (fun s : ℝ => s • w) w t := by
      simpa using (hasDerivAt_id' t).smul_const w
    have eq : g t * q = fderiv ℝ f (t • w) w := by
      rw [ham t ht]
      simp only [g, q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [eq]
    exact (df _ ht).hasFDerivAt.comp_hasDerivAt t path
  have inte : IntervalIntegrable (fun t => g t * q) MeasureTheory.volume 0 1 :=
    (cg.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt along inte
  rw [intervalIntegral.integral_mul_const, one_smul, zero_smul, f0, sub_zero] at ft
  let D := 2 * ∫ t in (0:ℝ)..1, g t
  have pD : 0 < D := mul_pos two_pos pg
  refine ⟨pD, ?_⟩
  change f w = ((Real.sqrt D * w.1)^2 + (Real.sqrt D * w.2)^2)/2
  rw [mul_pow, mul_pow, Real.sq_sqrt pD.le, ← ft]
  unfold D q
  ring

#check hamiltonian
#print axioms hamiltonian
#check radialMoment
#print axioms radialMoment
end P2B

import RoundTwo.ClearingIncidence
import Results.Model

/-! # The actual geometric minimum and real partial derivatives -/

noncomputable section
namespace RoundTwo.Clearing

open PolarVolumes.Incidence PolarVolumes.Fields PolarVolumes.Area RoundTwo.Cyclic
open MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (o : ι)

theorem real_derivative (a : ι → ℝ × ℝ) (x : ℝ × ℝ) (hσ : ∀ i, σ i ≠ i)
    (hx : x ∈ chamber a) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => signed σ a (x + t • basisPair ℝ j))
      (atPair x (F σ a o j) / atPair x (D a) ^ 2) 0 := by
  have h (i : ι) : IsUnit (1 - paired (a i) x) := isUnit_iff_ne_zero.mpr (hx i).ne'
  have hd := derivative_quotient σ a o x j hσ ((unit_D a x).mpr h)
  rw [Ring.inverse_eq_inv, mul_comm (_ : ℝ)⁻¹, ← div_eq_mul_inv] at hd
  rw [← hd, derivativeFormula σ a x _ h]
  unfold signed twiceArea
  simp_rw [edge_value]
  apply HasDerivAt.const_mul
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => moving_edge σ a x (basisPair ℝ j) hx i)
  convert he using 1
  unfold moment
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold paired
  ring

variable [Nonempty ι] (P : Fan ι)

omit [DecidableEq ι] [Nonempty ι] in
theorem fan_ne (i : ι) : cyclic P i ≠ i := by
  intro e
  have hp := prevNext P i
  rw [e] at hp
  have h := P.pos i
  rw [hp] at h
  simp [wedge, mul_comm] at h

theorem minimum_iff (b z : Plane) (hb : b ∈ interior P.body) (hz : z ∈ interior P.body) :
    IsMinOn P.polarArea (interior P.body) z ↔
      localized (cyclic P) (facets P b) o (xy (z - b)) := by
  rw [normalizedStationarity P b z hb hz, localized_iff _ _ _ _ (fan_ne P)]

theorem minimum_value (b z : Plane) (hb : b ∈ interior P.body) (hz : z ∈ interior P.body)
    (hm : IsMinOn P.polarArea (interior P.body) z) :
    let a := facets P b
    let x := xy (z - b)
    atPair x (N (cyclic P) a o * D a) ≠ 0 ∧ atPair x (N (cyclic P) a o) ≠ 0 ∧
      atPair x (D a) ≠ 0 ∧ (∀ j, atPair x (F (cyclic P) a o j) = 0) ∧
      P.polarArea z = value (cyclic P) a o x := by
  intro a x
  have hc := (normalizedStationarity P b z hb hz).mp hm
  obtain ⟨h,hn,hd⟩ := critical_nonzero (cyclic P) a o x (fan_ne P) hc
  refine ⟨h, hn, hd, ((minimum_iff o P b z hb hz).mp hm).2, ?_⟩
  rw [value_field (cyclic P) o a x (fan_ne P) hc]
  exact ((incidenceModel P b hb).2.1 z hz).2.1

end RoundTwo.Clearing

import RoundTwo.Nodes

/-! # Exact local expansions of the transformed critical forms

The remainders are polynomial identities. The coefficients multiplying
the pure squares are units at the crossing. The companion expansion
follows by exchanging the two lines.
-/

noncomputable section
namespace RoundTwo.Nodes

open MvPolynomial Cyclic
local notation "S" => MvPolynomial (Fin 3) ℚ

variable {n : ℕ} (P : CData n)

/-- Determinant of the change from the X,Y to the u,v derivatives. -/
theorem basis_det {a b : ℚ × ℚ} (hd : det a b ≠ 0) :
    det (along a b) (along b a) = (det a b)⁻¹ := by
  have hs : det b a = -det a b := by unfold det; ring
  change (along a b).1 * (along b a).2 - (along a b).2 * (along b a).1 = _
  simp only [along, hs]
  field_simp
  unfold det
  ring

variable {d : ℚ × ℚ} {u v W N D : S}

/-- First-order expansion with an explicitly factored quadratic remainder. -/
theorem linear_expansion (du : deriv d u = 1) (dv : deriv d v = 0)
    (hD : D = u*v*W) :
    critical d D N = -(N*W) * v + u*v*(W*deriv d N - N*deriv d W) := by
  rw [factor du dv hD, transverse]
  ring

/-- The mixed quadratic term cancels exactly. -/
theorem square_expansion {A B : S} (du : deriv d u = 1) (dv : deriv d v = 0)
    (hD : D = u*v*W) (hN : N = u*A + v*B) :
    critical d D N = -(B*W) * v^2 +
      u^2*v*(W*deriv d A - A*deriv d W) +
      u*v^2*(W*deriv d B - B*deriv d W) := by
  rw [linear_expansion du dv hD, hN]
  simp only [deriv_add, deriv_mul, du, dv]
  ring

/-- At a finite adjacent crossing the first critical form in the new
coordinates is a unit multiple of v modulo the product uv. -/
theorem adjacent_initial {i j : Fin n} (hij : i ≠ j)
    (hd : det (P.a i) (P.a j) ≠ 0) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0) (ha : P.Adj i j) :
    eval x P.N ≠ 0 ∧ ∃ T R : S, eval x T ≠ 0 ∧
      critical (along (P.a i) (P.a j)) P.D P.N =
        T * P.L j + P.L i * P.L j * R := by
  have hn : eval x P.N ≠ 0 := fun h => (numerator_zero_iff P hij hz hi hj).mp h ha
  refine ⟨hn, -(P.N * rest P i j), _, ?_, linear_expansion (along_left hd)
    (along_right _ _) (denominator P i j hij)⟩
  rw [map_neg, map_mul]
  exact neg_ne_zero.mpr (mul_ne_zero hn (rest_ne P hij hz hi hj))

/-- The same split gives the two nonzero linear coefficients of N and both
pure quadratic initial terms, with cubic errors divisible by u²v or uv². -/
theorem nonadjacent_initial {i j : Fin n} (hij : i ≠ j)
    (hd : det (P.a i) (P.a j) ≠ 0) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0) (ha : ¬ P.Adj i j) :
    ∃ A B R T R' T' : S, eval x A ≠ 0 ∧ eval x B ≠ 0 ∧ eval x (rest P i j) ≠ 0 ∧
      P.N = P.L i * A + P.L j * B ∧
      critical (along (P.a i) (P.a j)) P.D P.N =
        -(B * rest P i j) * P.L j ^ 2 +
        P.L i ^ 2 * P.L j * R + P.L i * P.L j ^ 2 * T ∧
      critical (along (P.a j) (P.a i)) P.D P.N =
        -(A * rest P i j) * P.L i ^ 2 +
        P.L j ^ 2 * P.L i * R' + P.L j * P.L i ^ 2 * T' := by
  have hn := (numerator_zero_iff P hij hz hi hj).mpr ha
  obtain ⟨A,B,h,hB⟩ := numerator_split P hij hz hi hj hn
  have du : deriv (along (P.a i) (P.a j)) (P.L i) = 1 := along_left hd
  have dv : deriv (along (P.a i) (P.a j)) (P.L j) = 0 := along_right _ _
  have hA := numerator_deriv P hij.symm hz hj hi hn dv du
  rw [h] at hA
  have h' : P.N = P.L j * B + P.L i * A := h.trans (add_comm _ _)
  have hD : P.D = P.L j * P.L i * rest P i j := by
    rw [denominator P i j hij, mul_comm (P.L i) (P.L j)]
  refine ⟨A,B,_,_,_,_,?_,hB,rest_ne P hij hz hi hj,h,
    square_expansion du dv (denominator P i j hij) h,
    square_expansion (along_left (det_flip hd)) (along_right _ _) hD h'⟩
  simpa [deriv_add, deriv_mul, du, dv, hi, hj] using hA

end RoundTwo.Nodes

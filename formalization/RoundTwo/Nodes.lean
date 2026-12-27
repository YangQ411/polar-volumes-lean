import RoundTwo.NodesLocal
import RoundTwo.CData
import RoundTwo.CommonLine

/-! # Excluding a common divisor through any finite supporting-line crossing

All calculations take place over ℚ. The point can be any representative
with nonzero Z. The independent coordinates on the Z = 1 plane are
precisely the two normalized supporting forms.
-/

noncomputable section
namespace RoundTwo.Nodes

open MvPolynomial Cyclic Finset
local notation "S" => MvPolynomial (Fin 3) ℚ

variable {n : ℕ} (P : CData n)

/-- Coordinate map in the finite plane. -/
def chart (a b : ℚ × ℚ) (y : ℚ × ℚ) : ℚ × ℚ :=
  (eval ![y.1,y.2,1] (L a), eval ![y.1,y.2,1] (L b))

def unchart (a b : ℚ × ℚ) (y : ℚ × ℚ) : ℚ × ℚ :=
  (((1-y.1)*b.2 - (1-y.2)*a.2) / det a b,
   (a.1*(1-y.2) - b.1*(1-y.1)) / det a b)

theorem chart_inverse {a b : ℚ × ℚ} (hd : det a b ≠ 0) :
    Function.LeftInverse (unchart a b) (chart a b) ∧
    Function.RightInverse (unchart a b) (chart a b) := by
  constructor <;> intro y <;> apply Prod.ext <;> simp [chart, unchart, L] <;>
    field_simp <;> unfold det <;> ring

/-- No third line passes through the chosen point. -/
theorem third_ne {i j : Fin n} (hij : i ≠ j) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0)
    (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : eval x (P.L k) ≠ 0 := by
  intro hk
  have h := congrArg (eval x) (triangle_linear (P.a i) (P.a j) (P.a k))
  unfold CData.L at hi hj hk
  apply mul_ne_zero hz (P.tri i j k hij hki hkj)
  simpa only [map_sub, map_add, map_mul, eval_X, eval_C, hi, hj, hk,
    mul_zero, add_zero, sub_zero] using h

/-- Denominator with the two incident factors removed. -/
def rest (i j : Fin n) := ∏ k ∈ omitPair i j, P.L k

theorem denominator (i j : Fin n) (hij : i ≠ j) :
    P.D = P.L i * P.L j * rest P i j := by
  rw [mul_assoc, rest, omitPair, mul_prod_erase _ _ (by simp [hij.symm]),
    mul_prod_erase _ _ (mem_univ i)]
  rfl

theorem rest_ne {i j : Fin n} (hij : i ≠ j) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0) : eval x (rest P i j) ≠ 0 := by
  rw [rest, map_prod]
  apply prod_ne_zero_iff.mpr
  intro k hk
  simp [omitPair] at hk
  exact third_ne P hij hz hi hj k hk.2 hk.1

def far (i : Fin n) := (omitPair i (P.σ i)).erase (P.σ.symm i)

theorem mem_far {i j : Fin n} (hij : i ≠ j) : j ∈ far P i ↔ ¬ P.Adj i j := by
  simp only [far, omitPair, mem_erase, mem_univ, and_true, CData.Adj, not_or]
  constructor
  · rintro ⟨h,h',_⟩
    exact ⟨h', fun e => h (P.σ.eq_symm_apply.mpr e.symm)⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun e => h' (P.σ.eq_symm_apply.mp e).symm, h, hij.symm⟩

theorem numerator_zero_iff {i j : Fin n} (hij : i ≠ j) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0) :
    eval x P.N = 0 ↔ ¬ P.Adj i j := by
  rw [← mem_far P hij]
  change eval x (Nh P.σ P.a P.apex) = 0 ↔ j ∈ far P i
  rw [restriction P.σ P.a P.apex i P.ne (eval x) hi, eval_C]
  constructor
  · intro h
    by_contra h'
    apply (mul_ne_zero (P.coeff i) _) h
    apply prod_ne_zero_iff.mpr
    intro k hk
    have hki := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
    exact third_ne P hij hz hi hj k hki (fun he => h' (he ▸ hk))
  · intro h
    apply mul_eq_zero_of_right
    exact prod_eq_zero (f := fun k => eval x (L (P.a k))) h hj

/-- Restrict to u = 0 and extract v exactly once. The remaining factors are
units at this point. This also gives the local representation N = uA + vB. -/
theorem numerator_split {i j : Fin n} (hij : i ≠ j) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0) (hn : eval x P.N = 0) :
    ∃ A B : S, P.N = P.L i * A + P.L j * B ∧ eval x B ≠ 0 := by
  have hm := (mem_far P hij).mpr ((numerator_zero_iff P hij hz hi hj).mp hn)
  obtain ⟨A,hA⟩ := restriction_dvd P.σ P.a P.apex i P.ne
  refine ⟨A, C (lineCoeff P.σ P.a i) * ∏ k ∈ (far P i).erase j, P.L k, ?_, ?_⟩
  · rw [mul_left_comm (P.L j), mul_prod_erase _ _ hm]
    exact sub_eq_iff_eq_add.mp hA
  · rw [map_mul, eval_C, map_prod]
    refine mul_ne_zero (P.coeff i) (prod_ne_zero_iff.mpr ?_)
    intro k hk
    obtain ⟨hkj, hk⟩ := mem_erase.mp hk
    have hki := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
    exact third_ne P hij hz hi hj k hki hkj

theorem numerator_deriv {i j : Fin n} (hij : i ≠ j) {x : Fin 3 → ℚ} (hz : x 2 ≠ 0)
    (hi : eval x (P.L i) = 0) (hj : eval x (P.L j) = 0) (hn : eval x P.N = 0)
    {d : ℚ × ℚ} (di : deriv d (P.L i) = 0) (dj : deriv d (P.L j) = 1) :
    eval x (deriv d P.N) ≠ 0 := by
  obtain ⟨A,B,h,hB⟩ := numerator_split P hij hz hi hj hn
  rw [h]
  simpa [deriv_mul, deriv_add, di, dj, hi, hj] using hB

/-- Any common divisor of the two actual critical forms is a unit at a
finite node. No homogeneity hypothesis is imposed on the divisor. -/
theorem finite_ne (i j : Fin n) (hij : i ≠ j) (hdet : det (P.a i) (P.a j) ≠ 0)
    (H : S) (hX : H ∣ P.F 0) (hY : H ∣ P.F 1)
    (x : Fin 3 → ℚ) (hz : x 2 ≠ 0) (hi : eval x (P.L i) = 0)
    (hj : eval x (P.L j) = 0) : eval x H ≠ 0 := by
  have du := along_left hdet
  have dv := along_right (P.a i) (P.a j)
  have eu := along_right (P.a j) (P.a i)
  have ev := along_left (det_flip hdet)
  exact local_ne (Common.prime_L _) (Common.prime_L _) hi hj du dv eu ev
    (denominator P i j hij) (rest_ne P hij hz hi hj)
    (fun hn => ⟨numerator_deriv P hij.symm hz hj hi hn dv du,
      numerator_deriv P hij hz hi hj hn eu ev⟩)
    (transformed_dvd (D := P.D) (N := P.N) hX hY _)
    (transformed_dvd (D := P.D) (N := P.N) hX hY _)

theorem finite_exists (i j : Fin n) (hij : i ≠ j) (hdet : det (P.a i) (P.a j) ≠ 0)
    (H : S) (hX : H ∣ P.F 0) (hY : H ∣ P.F 1) :
    ∃ x : Fin 3 → ℚ, x 2 = 1 ∧ eval x (P.L i) = 0 ∧ eval x (P.L j) = 0 ∧
      eval x H ≠ 0 := by
  let y := unchart (P.a i) (P.a j) (0,0)
  let x : Fin 3 → ℚ := ![y.1,y.2,1]
  have hy : chart (P.a i) (P.a j) y = (0,0) := (chart_inverse hdet).2 _
  have hi : eval x (P.L i) = 0 := congrArg Prod.fst hy
  have hj : eval x (P.L j) = 0 := congrArg Prod.snd hy
  exact ⟨x, rfl, hi, hj, finite_ne P i j hij hdet H hX hY x one_ne_zero hi hj⟩

end RoundTwo.Nodes
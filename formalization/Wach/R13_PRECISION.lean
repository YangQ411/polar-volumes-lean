import Wach.Jets

/-! Coordinate identities polynomial even on a supporting line. -/

noncomputable section
namespace Wach

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

theorem step_ne (hn : 3 ≤ n) (i : Fin n) : i+1 ≠ i := by
  intro h
  have ho : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have : 1 < n := by omega
  have := congrArg Fin.val ho
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this

theorem cycleSum (f : Fin n → K) : ∑ i, f (i+1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f

namespace Frame
variable (P : Frame K n)

def omitD (x : Pt K) (i : Fin n) := ∏ j ∈ Finset.univ.erase i, P.slack x j

theorem twoOmissions (hn : 3 ≤ n) (x : Pt K) (i : Fin n) :
    (∏ j ∈ others i, P.slack x j) * P.slack x (i+1) = P.omitD x i ∧
    (∏ j ∈ others i, P.slack x j) * P.slack x i = P.omitD x (i+1) := by
  unfold others omitD
  constructor
  · exact Finset.prod_erase_mul _ _ (by simp [step_ne hn i])
  · rw [Finset.erase_right_comm]
    exact Finset.prod_erase_mul _ _ (by simp [(step_ne hn i).symm])

theorem cramer (h : P.Incident) (x : Pt K) (i : Fin n) :
    P.k i * ((P.v i).1 - x.1) =
      P.sense * (P.slack x (i+1) * (P.w i).2 - P.slack x i * (P.w (i+1)).2) ∧
    P.k i * ((P.v i).2 - x.2) =
      P.sense * (P.slack x i * (P.w (i+1)).1 - P.slack x (i+1) * (P.w i).1) := by
  obtain ⟨a,b⟩ := h i
  unfold slack dot at *
  unfold k det
  rw [eq_neg_of_add_eq_zero_left a, eq_neg_of_add_eq_zero_left b]
  constructor <;> ring

theorem telescope (hn : 3 ≤ n) (h : P.Incident) (x : Pt K) (i : Fin n) :
    P.Ai x i * ((P.v i).1 - x.1) =
      P.sense * (P.omitD x i * (P.w i).2 - P.omitD x (i+1) * (P.w (i+1)).2) ∧
    P.Ai x i * ((P.v i).2 - x.2) =
      P.sense * (P.omitD x (i+1) * (P.w (i+1)).1 - P.omitD x i * (P.w i).1) := by
  obtain ⟨a,b⟩ := P.twoOmissions hn x i
  obtain ⟨c,d⟩ := P.cramer h x i
  unfold Ai
  rw [← a, ← b, mul_comm (P.k i), mul_assoc, c, mul_assoc _ (P.k i), d]
  constructor <;> ring

theorem polynomialPrecision (hn : 3 ≤ n) (h : P.Incident) (x : Pt K) :
    (∑ i, P.Ai x i * (P.v i).1) = P.A x * x.1 ∧
    (∑ i, P.Ai x i * (P.v i).2) = P.A x * x.2 := by
  unfold A
  constructor
  · rw [Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, fun i => (P.telescope hn h x i).1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      cycleSum (fun i => P.omitD x i * (P.w i).2), sub_self, mul_zero]
  · rw [Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, fun i => (P.telescope hn h x i).2]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      cycleSum (fun i => P.omitD x i * (P.w i).1), sub_self, mul_zero]

end Frame

section
variable {F : Type*} [Field F]

namespace Frame
variable (P : Frame F n)
theorem precision (hn : 3 ≤ n) (h : P.Incident) (x : Pt F) (ha : P.A x ≠ 0) :
    P.bary (P.prob x) = x := by
  obtain ⟨a,b⟩ := P.polynomialPrecision hn h x
  unfold bary prob
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, a, b, mul_div_cancel_left₀ _ ha]

end Frame

theorem basePrecision (P : Frame F n) (hn : 3 ≤ n) (h : P.Incident) :
    (∀ x, P.A x ≠ 0 → P.bary (P.prob x) = x) ∧
    Set.InjOn P.prob {x | P.A x ≠ 0} := by
  refine ⟨P.precision hn h, ?_⟩
  intro x hx y hy he
  exact (P.precision hn h x hx).symm.trans ((congrArg P.bary he).trans (P.precision hn h y hy))

namespace Frame

variable (P : Frame F n)

private theorem dot_norm (a b v : Fin n → F) (x y : F) (ha : total a ≠ 0)
    (h : ∑ i, a i * v i = total a * x)
    (h' : ∑ i, b i * v i = total a * y + total b * x) :
    ∑ i, normalizedDot a b i * v i = y := by
  simp only [normalizedDot, quotientDot, div_mul_eq_mul_div, sub_mul]
  simp_rw [mul_right_comm (b _) (total a), mul_right_comm (a _) (total b)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,h,h']
  field_simp
  ring

theorem differential_precision (hn : 3 ≤ n) (h : P.Incident)
    (x d : Pt F) (ha : P.A x ≠ 0) : P.bary (P.dp x d) = d := by
  obtain ⟨a,b⟩ := P.polynomialPrecision hn h x
  obtain ⟨c,e⟩ := P.dual.polynomialPrecision hn (P.map_incident _ h) (jet x d)
  replace c := congrArg TrivSqZeroExt.snd c
  replace e := congrArg TrivSqZeroExt.snd e
  simp only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, P.dual_A] at c e
  have va : ∀ i, TrivSqZeroExt.snd (P.dual.v i).1 = 0 := fun _ => rfl
  have vb : ∀ i, TrivSqZeroExt.snd (P.dual.v i).2 = 0 := fun _ => rfl
  simp only [va, vb, mul_zero, zero_add] at c e
  rw [← show P.dA x d = TrivSqZeroExt.snd (P.dual.A (jet x d)) from rfl, P.dA_sum] at c e
  exact Prod.ext (dot_norm (P.Ai x) (P.dAi x d) (fun i => (P.v i).1) x.1 d.1 ha a c)
    (dot_norm (P.Ai x) (P.dAi x d) (fun i => (P.v i).2) x.2 d.2 ha b e)

end Frame

theorem R13_PRECISION (P : Frame F n) (hn : 3 ≤ n) (h : P.Incident) :
    (∀ x, (∑ i, P.Ai x i * (P.v i).1) = P.A x * x.1 ∧
      (∑ i, P.Ai x i * (P.v i).2) = P.A x * x.2) ∧
    (∀ x, P.A x ≠ 0 → P.bary (P.prob x) = x) ∧
    Set.InjOn P.prob {x | P.A x ≠ 0} ∧
    ∀ x d, P.A x ≠ 0 → total (P.dp x d) = 0 ∧ P.bary (P.dp x d) = d :=
  ⟨P.polynomialPrecision hn h, P.precision hn h, (basePrecision P hn h).2, fun x d ha =>
    ⟨normalizedDot_sum _ _, P.differential_precision hn h x d ha⟩⟩

end
end Wach

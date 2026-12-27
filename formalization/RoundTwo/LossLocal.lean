import RoundTwo.CData
import RoundTwo.JetsCharts
import Mathlib.Tactic.LinearCombination

/-! # Vanishing of the reduced generators at selected crossings

All identities preceding the chart maps hold in the homogeneous polynomial ring.
This keeps the mixed term visible and permits a separate order computation at Z=0.
-/

noncomputable section
namespace RoundTwo.Loss
open MvPolynomial Finset Jets
variable {n : ℕ} (P : CData n) {i j : Fin n}

theorem denominator (h : i ≠ j) : ∃ W, P.D = P.L i * P.L j * W := by
  refine ⟨∏ k ∈ Cyclic.omitPair i j, P.L k, ?_⟩
  rw [mul_assoc, Cyclic.omitPair, mul_prod_erase _ _ (by simp [h.symm]),
    mul_prod_erase _ _ (mem_univ i)]
  rfl

theorem numerator (h : i ≠ j) (ha : ¬ P.Adj i j) : ∃ A B, P.N = P.L i * A + P.L j * B := by
  obtain ⟨A,he⟩ := Cyclic.restriction_dvd P.σ P.a P.apex i P.ne
  have hn : j ≠ P.σ.symm i := fun e => ha (.inr (P.σ.eq_symm_apply.mp e).symm)
  have hj : j ≠ P.σ i := fun e => ha (.inl e)
  have hb : P.L j ∣ C (Cyclic.lineCoeff P.σ P.a i) *
      ∏ k ∈ (Cyclic.omitPair i (P.σ i)).erase (P.σ.symm i), P.L k :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem P.L (mem_erase.mpr ⟨hn, mem_erase.mpr ⟨hj, mem_erase.mpr ⟨h.symm, mem_univ j⟩⟩⟩)) _
  obtain ⟨B,hB⟩ := hb
  refine ⟨A,B,?_⟩
  rw [← hB]
  exact sub_eq_iff_eq_add.mp he

theorem point_zero (h : i ≠ j) (c : Chart (P.L i) (P.L j)) (s : Fin 3) :
    eval c.point (P.F s) = 0 := by
  obtain ⟨W,hw⟩ := denominator P h
  change eval c.point (P.D * pderiv s P.N - P.N * pderiv s P.D) = 0
  rw [hw]
  simp only [pderiv_mul, map_sub, map_add, map_mul, c.point_left, c.point_right,
    zero_mul, mul_zero, add_zero, sub_zero]

/-- The mixed term cancels before passage to any truncated algebra. -/
theorem squares (h : i ≠ j) (ha : ¬ P.Adj i j) (s : Fin 3) :
    ∃ R S, P.F s = P.L i ^ 2 * R + P.L j ^ 2 * S := by
  obtain ⟨W,hw⟩ := denominator P h
  obtain ⟨A,B,hn⟩ := numerator P h ha
  refine ⟨P.L j * (W * pderiv s A - A * pderiv s W) - A * W * pderiv s (P.L j),
    P.L i * (W * pderiv s B - B * pderiv s W) - B * W * pderiv s (P.L i), ?_⟩
  change P.D * pderiv s P.N - P.N * pderiv s P.D = _
  rw [hw, hn]
  simp only [map_add, pderiv_mul]
  ring

theorem full_zero (h : i ≠ j) (ha : ¬ P.Adj i j) (c : Chart (P.L i) (P.L j)) (s : Fin 3) :
    c.jet (P.F s) = 0 := by
  obtain ⟨R,S,he⟩ := squares P h ha s
  rw [he,map_add,map_mul,map_mul,map_pow,map_pow,c.jet_left,c.jet_right,u_sq,v_sq]
  simp

theorem order_two (h : i ≠ j) (ha : ¬ P.Adj i j) (c : Chart (P.L i) (P.L j)) (s t : Fin 3) :
    eval c.point (pderiv t (P.F s)) = 0 := by
  obtain ⟨R,S,he⟩ := squares P h ha s
  rw [he, pow_two, pow_two]
  simp only [pderiv_mul, map_add, map_mul, c.point_left, c.point_right, zero_mul, mul_zero, add_zero]

theorem finite (hf : ¬ P.Parallel i j) (c : Chart (P.L i) (P.L j)) :
    c.point 2 ≠ 0 := by
  intro hz
  have hi := c.point_left
  have hj := c.point_right
  simp [CData.L, Cyclic.L] at hi hj
  change c.point 2 - ((P.a i).1 * c.point 0 + (P.a i).2 * c.point 1) = 0 at hi
  change c.point 2 - ((P.a j).1 * c.point 0 + (P.a j).2 * c.point 1) = 0 at hj
  change Cyclic.det (P.a i) (P.a j) ≠ 0 at hf
  have hx : c.point 0 = 0 := by
    apply mul_left_cancel₀ hf
    unfold Cyclic.det
    linear_combination (P.a i).2 * hj - (P.a j).2 * hi + ((P.a j).2 - (P.a i).2) * hz
  have hy : c.point 1 = 0 := by
    apply mul_left_cancel₀ hf
    unfold Cyclic.det
    linear_combination (P.a j).1 * hi - (P.a i).1 * hj + ((P.a i).1 - (P.a j).1) * hz
  apply c.point_ne
  funext k
  fin_cases k <;> simp [hx,hy,hz]

theorem reduced_point (h : i ≠ j) (hf : ¬ P.Parallel i j) (c : Chart (P.L i) (P.L j))
    {s : Fin 3} {e : ℕ} {G : Form ℚ} (he : P.F s = X 2 ^ e * G) :
    eval c.point G = 0 := by
  have hz := point_zero P h c s
  rw [he,map_mul,map_pow,eval_X] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (finite P hf c))

theorem reduced_full (h : i ≠ j) (ha : ¬ P.Adj i j) (c : Chart (P.L i) (P.L j))
    {s : Fin 3} {e : ℕ} {G : Form ℚ} (he : P.F s = X 2 ^ e * G)
    (hf : e = 0 ∨ ¬ P.Parallel i j) : c.jet G = 0 := by
  have hz := full_zero P h ha c s
  rw [he, map_mul, map_pow] at hz
  rcases hf with rfl|hf
  · simpa using hz
  have hu : IsUnit (c.jet (X 2)) := by
    rw [unit_iff, c.residue_jet, eval_X]
    exact finite P hf c
  exact (hu.pow e).mul_right_eq_zero.mp hz

/-- At infinity the value after one division follows from the ambient Z derivative.
No cancellation in the local ring is needed. -/
theorem reduced_once (h : i ≠ j) (ha : ¬ P.Adj i j) (c : Chart (P.L i) (P.L j))
    {s : Fin 3} {G : Form ℚ} (he : P.F s = X 2 ^ 1 * G) :
    eval c.point G = 0 := by
  by_cases hz : c.point 2 = 0
  · have ht := order_two P h ha c s 2
    simpa [he,pderiv_mul,pderiv_X,hz] using ht
  have ht := point_zero P h c s
  rw [he,pow_one,map_mul,eval_X] at ht
  exact (mul_eq_zero.mp ht).resolve_left hz

end RoundTwo.Loss

import Results.HolderJet

noncomputable section
namespace PolarVolumes.Schauder
open MeasureTheory Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

set_option maxHeartbeats 1200000 in
/-- Dyadic potential criterion. No second derivative estimate for the sum is assumed. -/
theorem annular_potential {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A M : ℝ} {f : E → ℝ}
    {u : ℕ → E → ℝ} {g : ℕ → E → Grad E} {H : ℕ → E → Hess E}
    {a : ℕ → ℝ}, 0 ≤ A → 0 ≤ M → Continuous f → Bound univ α M f → Summable a →
    (∀ n x, HasFDerivAt (u n) (g n x) x) →
    (∀ n x, HasFDerivAt (g n) (H n x) x) →
    (∀ n x, |u n x| ≤ a n ∧ ‖g n x‖ ≤ a n) →
    (∀ v w : E, ∃ K, Annuli μ K (A*‖v‖*‖w‖) ∧
      ∀ n x, H n x v w = ∫ z, K n x z * f z ∂μ) →
    Jet univ α ((∑' n, a n) + (A*(M * 2^α)) * ((1 - ((2:ℝ)^α)⁻¹)⁻¹ + C))
      (fun x => ∑' n, u n x) := by
  obtain ⟨C,hC,h⟩ := series_estimate (μ:=μ) hα hα'
  refine ⟨C,hC,?_⟩
  intro A M f u g H a hA hM hf hb ha du dg hu reps
  let q := ((2:ℝ)^α)⁻¹
  let Z := A*(M * 2^α)
  have hz : 0 ≤ Z := by unfold Z; positivity
  obtain ⟨hq,hq',_⟩ := scales hα hα'
  have hgeom : Summable fun j => q^j := summable_geometric_of_lt_one hq.le hq'
  have hsum := ha.add (hgeom.mul_left Z)
  have est (n : ℕ) (x : E) : ‖H n x‖ ≤ Z*q^n := by
    apply op_bound (by unfold q; positivity)
    intro v w
    obtain ⟨K,hk,hk'⟩ := reps v w
    rw [hk']
    have hd (z) (hn : K n x z ≠ 0) : dist x z ≤ 2 * shell n := by
      linarith [hk.support n x z hn,dist_nonneg (x:=x) (y:=z)]
    refine (cancelled_bound hα hM hf hb (hk.integrable n x) (hk.mean n x) x n hd).trans ?_
    refine (mul_le_mul_of_nonneg_right (hk.size n x)
      (by positivity : 0 ≤ M * 2^α * ((2^α)⁻¹)^n)).trans ?_
    unfold Z q
    exact le_of_eq (by ring)
  have hj : (∑' n, a n) + Z*((1-q)⁻¹ + C) = (∑' n, (a n + Z*q^n)) + C*Z := by
    rw [ha.tsum_add (hgeom.mul_left Z),tsum_mul_left,tsum_geometric_of_lt_one hq.le hq']
    unfold q
    ring
  rw [hj]
  apply jet_series hsum du dg _ α _ (by positivity : 0 ≤ C*Z)
  · intro v w
    obtain ⟨K,hk,hk'⟩ := reps v w
    simp_rw [hk']
    have ht := (h hk hM hf hb).2
    rw [show C*Z*‖v‖*‖w‖ = C*(A*‖v‖*‖w‖*(M*2^α)) by unfold Z; ring]
    exact ht
  · intro n x
    have hn : 0 ≤ Z*q^n := by unfold q; positivity
    have ho := (abs_nonneg _).trans (hu n x).1
    exact ⟨(hu n x).1.trans (le_add_of_nonneg_right hn),
      (hu n x).2.trans (le_add_of_nonneg_right hn),(est n x).trans (le_add_of_nonneg_left ho)⟩

#print axioms annular_potential
end PolarVolumes.Schauder

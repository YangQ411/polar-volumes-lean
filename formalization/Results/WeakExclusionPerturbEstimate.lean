import Results.WeakExclusionPerturb

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}

variable {C M η : ℝ} {B : Matrix I I ℝ}

theorem pair_square (f : I → ℝ) {r : ℝ} (hf : ∀ i, (f i)^2 ≤ r) :
    (∑ i, f i)^2 ≤ 4*r := by
  rw [Fin.sum_univ_two]
  nlinarith [hf 0, hf 1, sq_nonneg (f 0 - f 1)]

theorem sandwich_bound (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (hu : ContDiff ℝ ∞ u) (x : Plane)
    (hA : ∀ i j, |hm φ x i j| ≤ C) (hB : ∀ i j, |B i j| ≤ η) :
    let A := hm φ x
    let H := hm u (p x)
    ((A * B * A * H).trace)^2 ≤ 16 * C^2 * η^2 * squareTrace (lift u p) x := by
  intro A H
  have e : (A * B * A * H).trace = ∑ i, ∑ j, B i j * (A * H * A) j i := by
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hu' : ∀ q ∈ K, ContDiffAt ℝ ∞ u q := fun _ _ => hu.contDiffAt
  have hs := smooth_lift P hφ hu'
  have hn := trace_nonneg hφ hp hs.1 hs.2 (transported P hφ hu') x
  have he (i j : I) : A j j * A i i ≤ C^2 := by
    rw [sq]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (hA j j) (hA i i) (abs_nonneg _) ((abs_nonneg _).trans (hA 0 0))))
  rw [e,show 16 * C^2 * η^2 * squareTrace (lift u p) x =
      4*(4*(η^2*(C^2*squareTrace (lift u p) x))) by ring]
  apply pair_square
  intro i
  apply pair_square
  intro j
  rw [mul_pow]
  exact mul_le_mul (sq_le_sq.mpr ((hB i j).trans (le_abs_self _)))
    ((sandwich_entry P hφ hp hu x j i).trans (mul_le_mul_of_nonneg_right (he i j) hn))
    (sq_nonneg _) (sq_nonneg _)

theorem gradient_square (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (x z : Plane)
    (hA : ∀ i j, |hm φ x i j| ≤ C) (i : I) :
    (∑ j, hm φ x i j * z j)^2 ≤ C*Q φ x z := by
  have hq : 0 ≤ Q φ x z := by
    by_cases hz : z = 0
    · simp [hz,Q]
    exact (hp x z hz).le
  have he : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  have h := (positive_det hφ hp x).2.le
  apply le_trans _ (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hA i i)) hq)
  fin_cases i <;> simp [hm,Q,Fin.sum_univ_two,he]
  · linarith only [mul_nonneg h (sq_nonneg (z 1))]
  · linarith only [mul_nonneg h (sq_nonneg (z 0))]

theorem drift_square (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (x z : Plane)
    (hA : ∀ i j, |hm φ x i j| ≤ C) {b : Plane} (hb : ∀ i, |b i| ≤ M) :
    (∑ i, b i * ∑ j, hm φ x i j * z j)^2 ≤ 4*M^2*C*Q φ x z := by
  rw [show 4*M^2*C*Q φ x z = 4*(M^2*(C*Q φ x z)) by ring]
  apply pair_square
  intro i
  rw [mul_pow]
  exact mul_le_mul (sq_le_sq.mpr ((hb i).trans (le_abs_self _)))
    (gradient_square hφ hp x z hA i) (sq_nonneg _) (sq_nonneg _)

#print axioms sandwich_bound
#print axioms gradient_square
#print axioms drift_square
end PolarVolumes.Gap

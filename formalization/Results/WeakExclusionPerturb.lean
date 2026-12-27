import Results.WeightedTransport

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}


/-- The two possible entries of the first row of A H A, for real symmetric
A = [[a,b],[b,c]], H = [[r,s],[s,z]]. The determinant need only be
nonnegative. The trace controls the full contraction even at high condition number. -/
theorem sandwich_squares (a b c r s z : ℝ) (ha : 0 < a) (hd : 0 ≤ a*c - b^2) :
    let v := a*r+b*s
    let w := b*r+c*s
    let m := a*s+b*z
    let n := b*s+c*z
    let T := v^2 + n^2 + 2*w*m
    (a*v+b*m)^2 ≤ a*a*T ∧ (b*v+c*m)^2 ≤ a*c*T := by
  intro v w m n T
  let d := a*c-b^2
  have de : 0 ≤ d := hd
  have e : a*a*T = (a*v+b*m)^2 + 2*d*m^2 + (d*z)^2 := by
    dsimp only [T,v,w,m,n,d]
    ring
  constructor
  · rw [e]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  have ac : 0 ≤ a*c := sub_nonneg.mp hd |>.trans' (sq_nonneg _)
  calc
    a^2 * (b*v+c*m)^2 ≤ a^2 * (b*v+c*m)^2 +
        (d*(a*v)^2 + a*c*(d*m^2+(d*z)^2)) := le_add_of_nonneg_right (by positivity)
    _ = a*c * ((a*v+b*m)^2 + 2*d*m^2 + (d*z)^2) := by unfold d; ring
    _ = a^2 * (a*c*T) := by rw [← e]; ring

set_option maxHeartbeats 900000 in
theorem sandwich_entry (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (hu : ContDiff ℝ ∞ u) (x : Plane) (i j : I) :
    let A := hm φ x
    let H := hm u (p x)
    ((A * H * A) i j)^2 ≤ A i i * A j j * squareTrace (lift u p) x := by
  intro A H
  have hd (i j : I) : D j (lift u p i) x = H i 0*A 0 j + H i 1*A 1 j :=
    chain_rule P hφ x (D_diff hu i _) j
  have ah : A 1 0 = A 0 1 := commute hφ x 0 1
  have hh : H 1 0 = H 0 1 := commute hu (p x) 0 1
  have ha : 0 < A 0 0 := (positive_det hφ hp x).1
  have hc : 0 < A 1 1 := by
    simpa [Q,Fin.sum_univ_two,A,hm] using hp x ![0,1]
      (fun he => by have := congrFun he 1; simp at this)
  have det : 0 < A 0 0 * A 1 1 - (A 0 1)^2 := (positive_det hφ hp x).2
  have h₁ := sandwich_squares _ _ _ (H 0 0) (H 0 1) (H 1 1) ha det.le
  have h₂ := sandwich_squares _ _ _ (H 1 1) (H 0 1) (H 0 0) hc
    (show 0 ≤ A 1 1 * A 0 0 - (A 0 1)^2 by rw [mul_comm]; exact det.le)
  dsimp only at h₁ h₂
  unfold squareTrace
  rw [hd,hd,hd,hd]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ah,hh]
  · convert h₁.1 using 1 <;> ring
  · convert h₁.2 using 1 <;> ring
  · convert h₂.2 using 1 <;> ring
  · convert h₂.1 using 1 <;> ring

#print axioms sandwich_squares
#print axioms sandwich_entry
end PolarVolumes.Gap

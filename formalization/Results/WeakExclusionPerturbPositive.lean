import Results.WeakExclusionPerturbEstimate
import Results.WeakPolynomial

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}

open PolyCore
variable {C η : ℝ} {B F : Plane → Matrix I I ℝ} {σ : Plane → ℝ}
    {d : I → I → poly}

theorem perturb_positive (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (hF : ∀ x, F (p x) = hm φ x)
    (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)
    (hC : 1 ≤ C) (he : η ≤ 1/(100*C))
    (hA : ∀ x i j, |F (p x) i j| ≤ C)
    (hB : ∀ x i j, |B (p x) i j| ≤ η)
    (hσ : ∀ x, |σ (p x)-1| ≤ η) (x z : Plane) :
    0 ≤ ∑ i, z i * ∑ j, (d i j).val (p x) * z j := by
  have hx : p x ∈ interior K := P.image ▸ mem_range_self x
  have hq : 0 ≤ Q φ x z := by
    by_cases hz : z = 0
    · simp [hz,Q]
    exact (hp x z hz).le
  let v : Plane := fun i => ∑ j, F (p x) i j * z j
  have hv (i : I) : (v i)^2 ≤ C*Q φ x z := by
    have h := hA x
    rw [hF] at h
    dsimp only [v]
    rw [hF]
    exact gradient_square hφ hp x z h i
  have hh : 0 ≤ η := (abs_nonneg _).trans (hσ x)
  have ht (i j : I) : -(η*(C*Q φ x z)) ≤ B (p x) i j * (v i * v j) := by
    have h : |v i*v j| ≤ C*Q φ x z := by
      rw [abs_mul]
      nlinarith [sq_abs (v i),sq_abs (v j),hv i,hv j,sq_nonneg (|v i|-|v j|)]
    apply (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul (hB x i j) h (abs_nonneg _) hh
  have hsum : -(4*η*C)*Q φ x z ≤ ∑ i, ∑ j, B (p x) i j * (v i * v j) := by
    simp only [Fin.sum_univ_two]
    linarith only [ht 0 0,ht 0 1,ht 1 0,ht 1 1]
  have hc : 0 < C := zero_lt_one.trans_le hC
  have he' := (le_div_iff₀ (by positivity : 0 < 100*C)).mp he
  have hs : 0 ≤ σ (p x) + -(4*η*C) := by
    nlinarith [mul_le_mul_of_nonneg_left hC hh,(abs_le.mp (hσ x)).1]
  have eqn : (∑ i, z i * ∑ j, (d i j).val (p x) * z j) =
      σ (p x)*Q φ x z + ∑ i, ∑ j, B (p x) i j * (v i * v j) := by
    have sy : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
    simp [hd _ hx,v,hF,hm,Q,Fin.sum_univ_two,Matrix.mul_apply,sy]
    ring
  rw [eqn]
  linarith only [mul_nonneg hs hq,hsum]

theorem perturb_symmetric (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hF : ∀ x, F (p x) = hm φ x)
    (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)
    (hB : ∀ y ∈ interior K, ∀ i j, B y i j = B y j i)
    (x : Plane) (i j : I) : (d i j).val (p x) = (d j i).val (p x) := by
  have hx : p x ∈ interior K := P.image ▸ mem_range_self x
  have sy : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  fin_cases i <;> fin_cases j <;>
    simp [hd _ hx,hF,hm,Fin.sum_univ_two,Matrix.mul_apply,sy,hB _ hx 1 0] <;> ring

#print axioms perturb_positive
#print axioms perturb_symmetric
end PolarVolumes.Gap

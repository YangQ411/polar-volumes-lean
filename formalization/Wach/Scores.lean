import Wach.Jets

/-! Homogeneous scores evaluated on an arbitrary affine lift. -/

noncomputable section
namespace Wach
variable {K : Type*} [Field K] {n : ℕ}

def normalized (a : Fin n → K) (i : Fin n) := a i / total a

theorem score_normalize (u a b : Fin n → K) (hn : ∀ i, a i ≠ 0) (ht : total a ≠ 0) :
    score u (normalized a) (normalizedDot a b) = homogeneousScore u a b := by
  unfold homogeneousScore score
  rw [show total u = ∑ i, u i from rfl, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold normalizedDot normalized quotientDot
  have := hn i
  field_simp

theorem homogeneous_rescale (u a b : Fin n → K) (t dt : K)
    (hn : ∀ i, a i ≠ 0) (ht : total a ≠ 0) (hz : t ≠ 0) :
    homogeneousScore u (fun i => t * a i) (fun i => t * b i + dt * a i) =
      homogeneousScore u a b := by
  have hc : score u (fun i => t * a i) (fun i => t * b i + dt * a i) =
      score u a b + total u * (dt/t) := by
    unfold score total
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hn i
    field_simp
  unfold homogeneousScore
  rw [hc]
  unfold total at *
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring

end Wach

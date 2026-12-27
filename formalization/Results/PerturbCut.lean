import Results.PerturbJet
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set Metric
set_option maxHeartbeats 1800000
variable {α M : ℝ}

def taper (x : E) := max 0 (min 1 (2 - 8 * ‖x‖))

theorem taper_eq {x : E} (hx : ‖x‖ ≤ 1/8) : taper x = 1 := by
  rw [taper,min_eq_left (by linarith : (1 : ℝ) ≤ 2 - 8 * ‖x‖),max_eq_right zero_le_one]

theorem taper_zero {x : E} (hx : 1/4 ≤ ‖x‖) : taper x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem taper_range (x : E) : 0 ≤ taper x ∧ taper x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem taper_lip (hα : 0 < α) (hl : α < 1) (x y : E) :
    ‖taper x - taper y‖ ≤ 8 * dist x y ^ α := by
  rw [Real.norm_eq_abs]
  rcases le_total (dist x y) 1 with he|he
  · have h : dist x y ≤ dist x y ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg he hα.le hl.le
    have e := abs_le.mp (abs_norm_sub_norm_le x y)
    rw [← dist_eq_norm] at e
    apply abs_le.mpr
    unfold taper
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith
  have a := taper_range x
  have b := taper_range y
  have d := Real.one_le_rpow he hα.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem taper_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : E → V) (hα : 0 < α) (hl : α < 1) (hm : 0 ≤ M)
    (hu : ∀ x, ‖x‖ < 1/4 → ‖g x‖ ≤ M)
    (hd : ∀ x y, ‖x‖ < 1/4 → ‖y‖ < 1/4 → ‖g x - g y‖ ≤ M * dist x y ^ α) :
    (∀ x, ‖taper x • g x‖ ≤ M) ∧
    ∀ x y, ‖taper x • g x - taper y • g y‖ ≤ 9*M*dist x y ^ α := by
  have t (x : E) : ‖taper x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (taper_range x).1]
    exact (taper_range x).2
  have out (x y : E) (hx : ‖x‖ < 1/4) (hy : 1/4 ≤ ‖y‖) :
      ‖taper x • g x - taper y • g y‖ ≤ 9*M*dist x y ^ α := by
    have h := taper_lip hα hl x y
    rw [taper_zero hy,sub_zero] at h
    rw [taper_zero hy,zero_smul,sub_zero,norm_smul]
    exact (mul_le_mul h (hu x hx) (norm_nonneg _) (by positivity)).trans
      (by nlinarith [mul_nonneg hm (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) α)])
  constructor
  · intro x
    by_cases h : ‖x‖ < 1/4
    · rw [norm_smul]
      exact (mul_le_mul (t x) (hu x h) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp [taper_zero (le_of_not_gt h),hm]
  intro x y
  by_cases hx : ‖x‖ < 1/4
  · by_cases hy : ‖y‖ < 1/4
    · rw [show taper x • g x - taper y • g y =
        taper x • (g x - g y) + (taper x - taper y) • g y by
          rw [smul_sub,sub_smul]; abel]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul]
      exact (add_le_add (mul_le_mul (t x) (hd x y hx hy) (norm_nonneg _) zero_le_one)
        (mul_le_mul (taper_lip hα hl x y) (hu y hy) (norm_nonneg _) (by positivity))).trans_eq
          (by ring)
    exact out x y hx (le_of_not_gt hy)
  by_cases hy : ‖y‖ < 1/4
  · rw [norm_sub_rev,dist_comm]
    exact out y x hy (le_of_not_gt hx)
  rw [taper_zero (le_of_not_gt hx),taper_zero (le_of_not_gt hy),zero_smul,zero_smul,
    sub_self,norm_zero]
  positivity

#print axioms taper_bound
end PolarVolumes.Schauder.Newton

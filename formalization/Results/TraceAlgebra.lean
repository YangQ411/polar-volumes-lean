import Results.WeightedPath

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Filter Set Topology
open scoped ContDiff
variable {g φ ψ : Plane → ℝ}

theorem lap_pos (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) (x : Plane) : 0 < lap φ ψ x := by
  obtain ⟨ha,hd⟩ := positive_det hφ hp x
  have h₀ := (positive_det hψ hq x).1
  have h₁ := hq x ![-Hess φ x 0 1,Hess φ x 0 0]
    (fun h => ha.ne' (congrFun h 1))
  have hs : Hess ψ x 1 0 = Hess ψ x 0 1 := commute hψ x 0 1
  simp only [Q,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hs] at h₁
  apply div_pos _ hd
  apply pos_of_mul_pos_right _ ha.le
  linarith only [h₁,mul_pos hd h₀]

theorem lap_smooth (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lap φ g) := by
  have h (i j : I) : ContDiff ℝ ∞ (fun x => Hess φ x i j) := D_inf (D_inf hφ i) j
  have k (i j : I) : ContDiff ℝ ∞ (fun x => Hess g x i j) := D_inf (D_inf hg i) j
  exact ((((h 1 1).mul (k 0 0)).add ((h 0 0).mul (k 1 1))).sub
    ((contDiff_const.mul (h 0 1)).mul (k 0 1))).div
    (((h 0 0).mul (h 1 1)).sub ((h 0 1).pow 2)) (fun x => (positive_det hφ hp x).2.ne')

theorem log_lap_smooth (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hψ : ContDiff ℝ ∞ ψ) (hq : Positive ψ) :
    ContDiff ℝ ∞ (fun x => Real.log (lap φ ψ x)) :=
  (lap_smooth hφ hp hψ).log (fun x => (lap_pos hφ hp hψ hq x).ne')

theorem lap_self (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (x : Plane) : lap φ φ x = 2 := by
  have hd : determinant φ x ≠ 0 := (positive_det hφ hp x).2.ne'
  rw [lap,div_eq_iff hd,determinant]
  ring

theorem hess_sub (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ) (x : Plane) (i j : I) :
    Hess (fun t => g t - ψ t) x i j = Hess g x i j - Hess ψ x i j := by
  unfold Hess
  rw [show D i (fun t => g t - ψ t) = fun t => D i g t - D i ψ t from
    funext (d_sub (hg.differentiable (by simp)) (hψ.differentiable (by simp)) i)]
  exact d_sub (D_diff hg i) (D_diff hψ i) j x

theorem hess_const (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : Plane) (i j : I) :
    Hess (fun t => c * g t) x i j = c * Hess g x i j := by
  unfold Hess
  rw [show D i (fun t => c * g t) = fun t => c * D i g t from
    funext (d_const (hg.differentiable (by simp)) c i)]
  exact d_const (D_diff hg i) c j x

theorem lap_sub (φ : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ) (x : Plane) :
    lap φ (fun t => g t - ψ t) x = lap φ g x - lap φ ψ x := by
  simp only [lap,hess_sub hg hψ]
  ring

theorem lap_const (φ : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : Plane) :
    lap φ (fun t => c * g t) x = c * lap φ g x := by
  simp only [lap,hess_const hg]
  ring

#print axioms lap_pos
#print axioms log_lap_smooth
#print axioms lap_sub
#print axioms lap_const
end PolarVolumes.Gap.Trace
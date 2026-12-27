import Extremal.Jacobi
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Matrix
open scoped ENNReal Real Matrix ContDiff Classical
namespace Extremal
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sqrt_smooth (G : E → Matrix ι ι ℝ)
    (hc : ∀ j l, ContDiff ℝ ∞ (fun x => G x j l)) (hp : ∀ x, 0 < (G x).det) :
    ContDiff ℝ ∞ (fun x => Real.sqrt (G x).det) := by
  apply ContDiff.sqrt _ (fun x => (hp x).ne')
  simp only [det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro j _
  exact hc _ _

theorem sqrt_path (F : ℝ → Matrix ι ι ℝ) (A B : Matrix ι ι ℝ)
    (hF : F 0 = A) (pos : 0 < A.det)
    (hh : ∀ j l, HasDerivAt (fun t => F t j l) ((Bᵀ * A + A * B) j l) 0) :
    HasDerivAt (fun t => Real.sqrt (F t).det) (Real.sqrt A.det * B.trace) 0 := by
  have hD := jac_deriv (A:=F) hh
  rw [hF,congruence_deriv] at hD
  have H := hD.sqrt (by rw [hF];exact pos.ne')
  rw [hF] at H
  have he : 2 * A.det * B.trace / (2 * √A.det) = √A.det * B.trace := by
    rw [div_eq_iff (by positivity)]
    linear_combination -2 * B.trace * Real.sq_sqrt pos.le
  rwa [he] at H
end Extremal
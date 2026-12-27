import Results.NewtonRadial
import Results.NewtonAnnuli
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

abbrev basis := EuclideanSpace.basisFun (Fin 4) ℝ

theorem outer_smooth : ContDiff ℝ ∞ outer :=
  psi_smooth.comp (contDiff_norm_sq ℝ)

lemma radialD (ψ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) (x : E) :
    HasFDerivAt (fun y : E => ψ (‖y‖^2)) (deriv ψ (‖x‖^2) • (2 • innerSL ℝ x)) x := by
  have h := (hs.differentiable (by simp) (‖x‖^2)).hasDerivAt
  exact HasDerivAt.comp_hasFDerivAt (h₂:=ψ) x h (hasStrictFDerivAt_norm_sq x).hasFDerivAt

theorem outer_second (x v : E) :
    fderiv ℝ (fderiv ℝ outer) x v v =
      4 * deriv (deriv psi) (‖x‖^2) * ⟪x,v⟫^2 + 2 * deriv psi (‖x‖^2) * ‖v‖^2 := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := 2 • (innerSL ℝ)
  have h : fderiv ℝ outer = (fun y : E => deriv psi (‖y‖^2)) • (⇑L) := by
    funext y
    exact (radialD psi psi_smooth y).fderiv
  rw [h,((radialD _ (smooth_d psi psi_smooth) x).smul L.hasFDerivAt).fderiv]
  have hinner (a b : E) : innerSL ℝ a b = ⟪a,b⟫ := rfl
  simp [L,two_smul,hinner,real_inner_self_eq_norm_sq]
  ring

theorem outer_lap (x : E) :
    (∑ i, fderiv ℝ (fderiv ℝ outer) x (basis i) (basis i)) = mass x := by
  simp_rw [outer_second,basis.orthonormal.1]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,basis.sum_sq_inner_left]
  simp [mass,radialLap]
  ring


theorem scaled_smooth (j : ℕ) : ContDiff ℝ ∞ (dilate outer j) :=
  contDiff_const.mul (outer_smooth.comp (stretch ((2:ℝ)^j)))

theorem scaled_lap (j : ℕ) (x : E) :
    (∑ i, fderiv ℝ (fderiv ℝ (dilate outer j)) x (basis i) (basis i)) =
      ((2:ℝ)^j)^4 * mass (((2:ℝ)^j) • x) := by
  let r := (2:ℝ)^j
  have hs : ContDiff ℝ ∞ (fderiv ℝ outer) := outer_smooth.fderiv_right (by simp)
  have h (y : E) : fderiv ℝ (dilate outer j) y = r^3 • fderiv ℝ outer (r • y) :=
    scale_D outer (outer_smooth.differentiable (by simp)) r 2 y
  rw [funext h,scale_D _ (hs.differentiable (by simp)) r 3 x,← outer_lap,Finset.mul_sum]
  rfl

#print axioms outer_lap
#print axioms scaled_lap
#print axioms scaled_smooth
end PolarVolumes.Schauder.Newton
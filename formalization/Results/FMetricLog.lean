import Results.FMetricLift
import Results.FCalabiMatrix
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


theorem Metric.deriv_det (m : Metric U) (i : Ix) :
    D i m.G.det = m.G.det * (m.Γ i).trace := by
  have h (a b : Ix) : D i (m.G a b) =
      m.G a 0 * m.Γ i 0 b + m.G a 1 * m.Γ i 1 b := by
    change dm i m.G a b = _
    rw [m.dG i,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Matrix.det_fin_two,map_sub,show ∀ f g : Fn U, D i (f*g) = D i f * g + f * D i g
    from wir_mul i _,h,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  ring

theorem Metric.log_det (m : Metric U) (L : Z4 → ℝ)
    (hL : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ L x)
    (he : m.G.det = rlift (fun x => Real.exp (L x)) (fun x hx => (hL x hx).exp))
    (j i : Ix) :
    m.P j i = B j (D i (rlift L hL)) := by
  have h := m.deriv_det i
  rw [he, D_exp_lift i L hL] at h
  have ht : (m.Γ i).trace = D i (rlift L hL) := by
    apply fn_ext
    intro x
    have h' := congrArg (ev x) h
    simp only [map_mul,ev_rlift] at h'
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h'.symm
  rw [← ht]
  simp only [Metric.P, Metric.R, Matrix.of_apply, Matrix.trace,Matrix.diag_apply,map_sum,bm,md_apply,B]

#print axioms Metric.log_det
end PolarVolumes.LocalLift.Calabi
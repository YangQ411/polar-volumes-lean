import Results.FCalabiCov
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)

def q := fun i => dm i m.P

theorem avg_cov (i : Ix) :
    m.avg (fun a b => m.cov a (anti b m.Γ) i) = forcing m.H m.P m.q m.Γ i := by
  have h : m.avg (fun a b => m.cov a (anti b m.Γ) i) =
      dm i (m.avg m.R) + m.Γ i * (m.avg m.R) - (m.avg m.R) * m.Γ i := by
    rw [m.rule]
    simp only [m.swap_R,avg,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    abel
  rw [h,m.ricci,show dm i (m.H * m.P) = _ from md_mul i _ _ _,
    show md i (-Complex.I) m.H = _ from m.dH i,Matrix.neg_mul,Matrix.mul_assoc,
    add_assoc,add_comm (m.H * md i (-Complex.I) m.P),neg_add_cancel_left]
  rfl

theorem avg_anti (i : Ix) :
    m.avg (fun b a => anti a (m.cov b m.Γ) i) = correction m.H m.P m.q m.Γ i := by
  have h (X : Fam (Fn U)) :
      m.avg (fun a b => ∑ p, m.R a b p i • X p) =
      ∑ p, (m.avg m.R) p i • X p := by
    simp only [avg, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,
      Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm (f:=fun p a => ∑ b, (m.H a b * m.R a b p i) • X p)]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have k : m.avg (fun b a => anti a (m.cov b m.Γ) i) =
      m.avg (fun a b => m.cov a (anti b m.Γ) i) + m.avg m.R * m.Γ i -
        m.Γ i * m.avg m.R - ∑ p, (m.avg m.R) p i • m.Γ p := by
    rw [← h m.Γ]
    simp only [m.comm_cov,avg,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul]
  rw [k,m.avg_cov,m.ricci]
  rfl

end Metric
end PolarVolumes.LocalLift.Calabi

import Results.FCalabiRicci
import Results.FCalabiStar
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

theorem L_trace :
    m.L m.G.trace = m.P.trace + traceGain m.G m.H m.Γ := by
  have h (a b : Ix) : md a (-Complex.I) (md b Complex.I m.G) =
      m.G * m.R a b + (m.Γ b)ᴴ * m.G * m.Γ a := by
    rw [md_comm,m.gr,← m.bG]
    unfold bm dm
    abel
  have hh : m.P = m.G * m.avg m.R := by
    rw [m.ricci,← Matrix.mul_assoc,m.gh,Matrix.one_mul]
  rw [hh]
  simp only [L,D,B,tr_deriv,h,Matrix.trace_add,mul_add,Finset.sum_add_distrib,traceGain,
    avg,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

end Metric
end PolarVolumes.LocalLift.Calabi

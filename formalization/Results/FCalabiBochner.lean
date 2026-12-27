import Results.FCalabiWeight
import Results.FCalabiTrace
import Results.FCalabiLap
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

def aux (r : Fn U) (k : ℝ) := r * r * energy m.G m.H m.Γ + cn (k:ℂ) * m.G.trace

theorem real_aux (r : Fn U) (hr : star r = r) (k : ℝ) :
    star (m.aux r k) = m.aux r k := by
  simp only [aux,energy,star_add,star_mul,hr,star_cn,m.star_pair,
    ← Matrix.trace_conjTranspose,m.sym,Complex.star_def,Complex.conj_ofReal]
  ring

theorem bochner (r : Fn U) (hr : star r = r) (k : ℝ) :
    m.L (m.aux r k) =
    r * r * lower m.G m.H m.P m.q m.Γ +
    frameSq m.G m.H (m.posD r) + dualSq m.G m.H (m.posB r) +
    m.cost r * energy m.G m.H m.Γ +
    cn (k:ℂ) * (m.P.trace + traceGain m.G m.H m.Γ) := by
  have hc (a : Ix) (z : ℂ) (f : Fn U) :
      wir a z (cn (k:ℂ) * f) = cn (k:ℂ) * wir a z f := by
    rw [wir_mul,wir_cn,zero_mul,zero_add]
  have hd : m.foldF (fun a b => m.cov a (anti b m.Γ)) =
      forcing m.H m.P m.q m.Γ := funext m.avg_cov
  have hb : m.foldF (fun a b => anti b (m.cov a m.Γ)) =
      correction m.H m.P m.q m.Γ := funext m.avg_anti
  rw [← m.L_trace,lower,← hd,← hb,m.sum_pair,m.pair_sum]
  have hw (a b : Ix) (f : Fn U) :
      D a (B b (cn (k:ℂ) * f)) = cn (k:ℂ) * D a (B b f) := by
    simp only [D,B,hc]
  simp only [aux,L,map_add,hw,m.mixed_energy r hr,frameSq,dualSq,cost,
    mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  simp only [mul_assoc,mul_comm,mul_left_comm]

#print axioms bochner
end Metric
end PolarVolumes.LocalLift.Calabi

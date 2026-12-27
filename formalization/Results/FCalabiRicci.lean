import Results.FCalabiMatrix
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

theorem bpot (i j k : Ix) : B i (m.G k j) = B k (m.G i j) := by
  have hr (j k : Ix) : m.G k j = star (m.G j k) := by
    exact congrArg (fun a : Mat U => a k j) m.sym.symm
  rw [hr j k,hr j i,B_star,B_star,m.pot i j k]

theorem r_swap (i b j k : Ix) : m.R i b j k = m.R k b j i :=
  congrArg (B b) (m.torsion i j k)

theorem gr (i b : Ix) :
    m.G * m.R i b = bm b (dm i m.G) - bm b m.G * m.Γ i := by
  have h := congrArg (bm b) (m.dG i)
  unfold bm at h
  rw [md_mul] at h
  exact eq_sub_of_add_eq' h.symm

theorem gr_swap (i b j k : Ix) : (m.G * m.R i b) j k = (m.G * m.R i j) b k := by
  rw [m.gr,m.gr]
  simp only [Matrix.sub_apply, Matrix.mul_apply, bm,dm,md_apply]
  rw [wir_comm b i,wir_comm j i, show wir b Complex.I (m.G j k) = _ from m.bpot b k j]
  congr 1
  exact Finset.sum_congr rfl fun a _ => congrArg (fun t => t*m.Γ i a k) (m.bpot b a j)

def avg (V : Ix → Ix → Mat U) : Mat U := ∑ a, ∑ b, m.H a b • V a b

theorem ricci : m.avg m.R = m.H * m.P := by
  suffices e : m.G * m.avg m.R = m.P by
    rw [← e,← Matrix.mul_assoc,m.hg,Matrix.one_mul]
  apply Matrix.ext
  intro j i
  simp only [avg,Finset.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    P,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [m.gr_swap a _ j i]
  have h := congrArg (fun M : Mat U => M a i)
    (show m.H * (m.G * m.R a j) = m.R a j by rw [← Matrix.mul_assoc,m.hg,Matrix.one_mul])
  rw [← m.r_swap a j a i]
  exact h

end Metric
end PolarVolumes.LocalLift.Calabi

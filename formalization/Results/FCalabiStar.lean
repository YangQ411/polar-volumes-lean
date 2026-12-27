import Results.FCalabiMatrix
import Results.FCalabiPair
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

theorem symH : m.Hᴴ = m.H := by
  have h := congrArg Matrix.conjTranspose m.gh
  rw [Matrix.conjTranspose_mul,m.sym,Matrix.conjTranspose_one] at h
  exact (Matrix.inv_eq_left_inv h).symm.trans (Matrix.inv_eq_left_inv m.hg)

theorem starH (a b : Ix) : star (m.H a b) = m.H b a :=
  congrArg (fun M : Mat U => M b a) m.symH

theorem transpose_deriv (i : Ix) (X : Mat U) :
    dm i Xᴴ = (bm i X)ᴴ := by
  apply Matrix.ext
  intro a b
  exact D_star i (X b a)

theorem bG (i : Ix) : bm i m.G = (m.Γ i)ᴴ * m.G := by
  have h := transpose_deriv i m.G
  rw [m.sym,m.dG] at h
  rw [← Matrix.conjTranspose_conjTranspose (bm i m.G),← h,
    Matrix.conjTranspose_mul,m.sym]

theorem tr_deriv (i : Ix) (z : ℂ) (A : Mat U) :
    wir i z A.trace = (md i z A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,md_apply,map_sum]

theorem star_pair (X Y : Fam (Fn U)) :
    star (pair m.G m.H X Y) = pair m.G m.H Y X := by
  simp only [pair,star_sum,star_mul,m.starH]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,m.sym,m.symH,
    Matrix.trace_mul_comm m.H]
  simp only [Matrix.mul_assoc]

def L (f : Fn U) := ∑ a, ∑ b, m.H a b * D a (B b f)

end Metric
end PolarVolumes.LocalLift.Calabi

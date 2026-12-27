import Results.FCalabiCov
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

def innerM (X Y : Mat U) := (Xᴴ * m.G * Y * m.H).trace

theorem inner_sub (X Y Z : Mat U) :
    m.innerM X (Y - Z) = m.innerM X Y - m.innerM X Z := by
  simp only [innerM,mul_sub,sub_mul,Matrix.trace_sub]

theorem inner_sum (X : Mat U) (Y : Ix → Mat U) :
    m.innerM X (∑ j, Y j) = ∑ j, m.innerM X (Y j) := by
  simp only [innerM,Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum]

theorem inner_scale (X Y : Mat U) (c : Fn U) :
    m.innerM X (c • Y) = c * m.innerM X Y := by
  rw [innerM,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]
  rfl

theorem din (X Y : Mat U) (a : Ix) :
    D a (m.innerM X Y) =
      m.innerM (bm a X) Y + m.innerM X (dm a Y + m.Γ a * Y - Y * m.Γ a) := by
  have hd := m.dG a
  have hh := m.dH a
  have ht := transpose_deriv a X
  unfold dm at *
  simp only [innerM,D,tr_deriv,md_mul,hd,hh,ht, Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_neg,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_neg]
  abel

theorem d_pair (X Y : Fam (Fn U)) (a : Ix) :
    D a (pair m.G m.H X Y) =
      pair m.G m.H (anti a X) Y + pair m.G m.H X (m.cov a Y) := by
  have hd (i j : Ix) : D a (m.H i j) = -∑ p, m.Γ a i p * m.H p j :=
    congrArg (fun M : Mat U => M i j) (m.dH a)
  have h (j : Ix) :
      ∑ i, D a (m.H i j) * m.innerM (X j) (Y i) =
        -∑ i, m.H i j * ∑ p, m.Γ a p i * m.innerM (X j) (Y p) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i p => m.H i j * (m.Γ a p i * m.innerM (X j) (Y p))),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh (x y : Ix → Fn U) (z : Fn U) :
        (-(∑ p, x p * y p)) * z = -∑ p, y p * (x p * z) := by
      simp only [Ix,Fin.sum_univ_two]
      ring
    exact (congrArg (fun v => v * m.innerM (X j) (Y i)) (hd i j)).trans
      (hh (fun p => m.Γ a i p) (fun p => m.H p j) _)
  change D a (∑ i, ∑ j, m.H i j * m.innerM (X j) (Y i)) =
    (∑ i, ∑ j, m.H i j * m.innerM (anti a X j) (Y i)) +
    (∑ i, ∑ j, m.H i j * m.innerM (X j) (m.cov a Y i))
  have hp (x y : Fn U) : D a (x*y) = D a x * y + x * D a y := wir_mul a _ _ _
  simp only [map_sum,hp,din,anti,cov,inner_sub,inner_sum,inner_scale,
    mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => D a (m.H i j) * m.innerM (X j) (Y i))]
  simp_rw [h]
  rw [Finset.sum_neg_distrib,Finset.sum_comm (f:=fun j i =>
    m.H i j * ∑ p, m.Γ a p i * m.innerM (X j) (Y p))]
  abel

end Metric
end PolarVolumes.LocalLift.Calabi

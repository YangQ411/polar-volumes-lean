import Results.FCalabiMax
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

/-- In the log determinant convention P is the negative of the Ricci matrix.
Adding the moving part leaves only prescribed entries. -/
def fixedP (a : ℝ) : Mat U := m.P + (cn (a:ℂ) : Fn U) • m.G

def fixedQ (a : ℝ) (i : Ix) : Mat U := dm i (m.fixedP a)

theorem fixed_HP (a : ℝ) :
    m.H * m.fixedP a = m.H * m.P + (cn (a:ℂ) : Fn U) • (1 : Mat U) := by
  rw [fixedP,Matrix.mul_add,Matrix.mul_smul,m.hg]

theorem fixed_HQ (a : ℝ) (i : Ix) :
    m.H * m.fixedQ a i = m.H * m.q i + (cn (a:ℂ) : Fn U) • m.Γ i := by
  have h : dm i (m.fixedP a) = m.q i + (cn (a:ℂ) : Fn U) • dm i m.G := by
    unfold fixedP
    rw [map_add,dm,md_smul,wir_cn,zero_smul,zero_add]
    rfl
  rw [fixedQ,h,Matrix.mul_add,Matrix.mul_smul]
  rfl

theorem forcing_cancel (a : ℝ) :
    forcing m.H (m.fixedP a) (m.fixedQ a) m.Γ = forcing m.H m.P m.q m.Γ := by
  funext i
  rw [forcing,forcing,m.fixed_HP,m.fixed_HQ,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
  abel

theorem fixed_contraction (a : ℝ) (i : Ix) :
    (∑ p, (m.H * m.fixedP a) p i • m.Γ p) =
      (∑ p, (m.H * m.P) p i • m.Γ p) + (cn (a:ℂ) : Fn U) • m.Γ i := by
  simp only [m.fixed_HP,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  congr 1
  simp [Matrix.one_apply]

theorem correction_cancel (a : ℝ) :
    correction m.H m.P m.q m.Γ =
      correction m.H (m.fixedP a) (m.fixedQ a) m.Γ + (cn (a:ℂ) : Fn U) • m.Γ := by
  funext i
  simp only [correction,Pi.add_apply,Pi.smul_apply,m.forcing_cancel,m.fixed_contraction]
  rw [m.fixed_HP,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  abel

theorem lower_cancel (a : ℝ) :
    lower m.G m.H m.P m.q m.Γ =
      lower m.G m.H (m.fixedP a) (m.fixedQ a) m.Γ +
        cn (a:ℂ) * energy m.G m.H m.Γ := by
  have h := m.pair_first (correction m.H (m.fixedP a) (m.fixedQ a) m.Γ)
    m.Γ m.Γ 1 (cn (a:ℂ))
  rw [one_smul,star_one,one_mul,star_cn,Complex.star_def,Complex.conj_ofReal] at h
  rw [lower,lower,m.forcing_cancel,m.correction_cancel,h,energy]
  abel

#print axioms lower_cancel
end Metric
end PolarVolumes.LocalLift.Calabi

import Results.FCompactTensor
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000


variable (G H P : Sq ℂ) (Q X : Fam ℂ) (r : ℝ)

lemma pair_scale : pair G H (r • Q) (r • X) = (r*r) • pair G H Q X := by
  simp only [pair,Pi.smul_apply,Matrix.conjTranspose_smul,star_trivial, Matrix.smul_mul,
    Matrix.trace_smul,mul_smul,Finset.smul_sum,mul_smul_comm]

lemma energy_scale : (energy G H (r • X)).re = r^2 * (energy G H X).re := by
  rw [energy,pair_scale,pow_two,energy]
  simp only [Complex.real_smul, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma gain_scale : (traceGain G H (r • X)).re = r^2 * (traceGain G H X).re := by
  have h : traceGain G H (r • X) = (r*r) • traceGain G H X := by
    simp only [traceGain,Pi.smul_apply,Matrix.conjTranspose_smul,star_trivial, Matrix.smul_mul,
      Matrix.trace_smul,mul_smul,Finset.smul_sum,mul_smul_comm]
  rw [h,pow_two]
  simp only [Complex.real_smul, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma forcing_scale : forcing H P (r • Q) (r • X) = r • forcing H P Q X := by
  funext i
  simp only [forcing,Pi.smul_apply,Matrix.mul_smul,smul_sub]

lemma correction_scale : correction H P (r • Q) (r • X) = r • correction H P Q X := by
  funext i
  simp only [correction,forcing_scale,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma lower_scale : (lower G H P (r • Q) (r • X)).re = r^2 * (lower G H P Q X).re := by
  rw [lower,forcing_scale,correction_scale,pair_scale,pair_scale,← smul_add,pow_two,lower]
  simp only [Complex.real_smul, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

#print axioms lower_scale
#print axioms gain_scale
end PolarVolumes.LocalLift.Calabi
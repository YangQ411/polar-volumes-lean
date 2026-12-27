import Results.CWeakMap
import Results.NewtonClassical
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V : Set Z} {θ f u : Z → ℝ} {C : Z → Block}

lemma jet_c2 {α N : ℝ} {v : E → ℝ} (hα : 0 < α) (hv : Jet univ α N v) :
    ContDiff ℝ 2 (v ∘ fourEquiv) := by
  have h : ContDiff ℝ (1+1) v := contDiff_succ_iff_fderiv.mpr
    ⟨fun x => (hv.1 x trivial).1,by simp,contDiff_one_iff_fderiv.mpr
      ⟨fun x => (hv.1 x trivial).2.1, jet_hessian_continuous hα hv⟩⟩
  exact h.comp fourEquiv.contDiff

lemma ibp1 (h : Test V θ) (_ho : IsOpen V)
    (hf : ∀ z ∈ V, ContDiffAt ℝ 1 f z) (i : Idx) :
    (∫ z in V, θ z * realGrad f z i) = -∫ z in V, realGrad θ z i * f z := by
  have hc : ContinuousOn f V := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z => realGrad f z i) V := fun z hz =>
    (((hf z hz).fderiv_right (m:=0) (by simp)).clm_apply
      (contDiffAt_const (c:=axis i))).continuousAt.continuousWithinAt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [h.zero z hz,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [(h.partial i).zero z hz,zero_mul])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=θ) (g:=f) (v:=axis i)
    ((h.partial i).mul_integrable hc) (h.mul_integrable hd) (h.mul_integrable hc)
    (fun x _ => h.smooth.differentiable (by simp) x)
    (fun x hx => (hf x (h.inside hx)).differentiableAt (by simp))

lemma flux_c1 (hC : SmoothCoeff V C) (hu : ContDiff ℝ 2 u) (i : Idx)
    (z : Z) (hz : z ∈ V) : ContDiffAt ℝ 1 (Sobolev.flux C u i) z := by
  unfold Sobolev.flux Matrix.mulVec dotProduct
  apply ContDiffAt.sum
  intro j _
  exact ((hC z hz i j).of_le (m:=1) (by simp)).mul ((hu.contDiffAt.fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c:=axis j)))

theorem classical_div (hC : SmoothCoeff V C) (ho : IsOpen V)
    (hu : ContDiff ℝ 2 u) {θ : Z → ℝ} (hθ : Test V θ) :
    (∫ z in V, θ z * Sobolev.divergence C u z) =
      -∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * realGrad u z j := by
  have hi (i : Idx) : IntegrableOn (fun z => θ z * realGrad (Sobolev.flux C u i) z i) V := by
    apply Integrable.integrableOn
    apply hθ.mul_integrable
    intro z hz
    exact ((((flux_c1 hC hu i z hz).fderiv_right (m:=0) (by simp)).clm_apply
      (contDiffAt_const (c:=axis i))).continuousAt.continuousWithinAt)
  have hj (i j : Idx) : IntegrableOn
      (fun z => (realGrad θ z i * C z i j) * realGrad u z j) V := by
    simp only [mul_assoc]
    apply Integrable.integrableOn
    apply (hθ.partial i).mul_integrable
    intro z hz
    exact ((hC z hz i j).continuousAt.mul
      ((hu.contDiffAt.fderiv_right (m:=0) (by simp)).clm_apply
        (contDiffAt_const (c:=axis j))).continuousAt).continuousWithinAt
  simp only [Sobolev.divergence,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ibp1 hθ ho (flux_c1 hC hu i) i,← integral_finsetSum _ (fun j _ => hj i j)]
  simp only [Sobolev.flux,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

#print axioms jet_c2
#print axioms classical_div
end PolarVolumes.Schauder.Newton.Affine
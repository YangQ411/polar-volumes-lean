import Results.SobolevSecondInterior
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Mat4} {u θ χ η : Z → ℝ}

def firstResidual (C : Z → Mat4) (u θ : Z → ℝ) (z : Z) :=
  realGrad θ z ⬝ᵥ (C z *ᵥ realGrad u z) + θ z * divergence C u z

lemma test_identity (ho : IsOpen V) (hC : SmoothCoeff V C) (hu : ContDiff ℝ ∞ u)
    (hθ : Test V θ) :
    IntegrableOn (firstResidual C u θ) V ∧ ∫ z in V, firstResidual C u θ z = 0 := by
  have hf (i : Idx) := flux_smooth hC hu i
  have hi (i : Idx) : IntegrableOn (fun z => realGrad θ z i * flux C u i z) V :=
    ((hθ.partial i).mul_integrable (fun z hz =>
      (hf i z hz).continuousAt.continuousWithinAt)).integrableOn
  have hj (i : Idx) : IntegrableOn (fun z => θ z * realGrad (flux C u i) z i) V :=
    (hθ.mul_integrable (fun z hz =>
      (part_smooth (hf i z hz) i).continuousAt.continuousWithinAt)).integrableOn
  have ha := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hb := integrable_finsetSum Finset.univ (fun i _ => hj i)
  have he : firstResidual C u θ = fun z => (∑ i, realGrad θ z i * flux C u i z) +
      ∑ i, θ z * realGrad (flux C u i) z i := by
    funext z
    rw [firstResidual,divergence,Finset.mul_sum]
    rfl
  rw [he]
  refine ⟨ha.add hb,?_⟩
  rw [integral_add ha hb,integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hj i),← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [hθ.ibp ho (hf i) i,add_neg_cancel]

def ctest (χ u : Z → ℝ) := fun z => χ z * χ z * u z

lemma test_squared (hχ : Test V χ) (hu : ContDiff ℝ ∞ u) :
    Test V (ctest χ u) where
  smooth := (hχ.smooth.mul hχ.smooth).mul hu
  compact := (hχ.compact.mul_right).mul_right
  inside := (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hχ.inside

def crossSq (C : Z → Mat4) (χ : Z → ℝ) (z : Z) :=
  let d := (C z)ᵀ *ᵥ ((2:ℝ) • realGrad χ z)
  d ⬝ᵥ d

lemma crossSq_bound (hC : SmoothCoeff V C) (hχ : Test V χ) {a : ℝ} (_ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, crossSq C χ z + a * χ z ^ 2 ≤ M := by
  have hc : ContinuousOn (fun z => crossSq C χ z + a * χ z ^ 2) (tsupport χ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hM : ContinuousAt C z := continuousAt_pi.mpr fun i =>
      continuousAt_pi.mpr fun j => (hC z (hχ.inside hz) i j).continuousAt
    have hG : ContinuousAt (realGrad χ) z := continuousAt_pi.mpr fun j =>
      (part_smooth hχ.smooth.contDiffAt j).continuousAt
    have hχ' := hχ.smooth.continuous.continuousAt (x:=z)
    unfold crossSq
    fun_prop
  obtain ⟨M,hM⟩ := (hχ.compact.image_of_continuousOn hc).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ tsupport χ
  · exact (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have h : Test (tsupport χ) χ := ⟨hχ.smooth,hχ.compact,Subset.rfl⟩
  have hd : realGrad χ z = 0 := funext fun i => (h.partial i).zero z hz
  simp [crossSq,hd,h.zero z hz]

set_option maxHeartbeats 1000000 in
lemma cacc_point (hu : ContDiff ℝ ∞ u) (hχ : Test V χ) {a M : ℝ} (ha : 0 < a)
    {z : Z} (hel : ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hm : crossSq C χ z + a * χ z ^ 2 ≤ M) (j : Idx) :
    a^2 * (χ z * part j u z)^2 ≤ 2*a*firstResidual C u (ctest χ u) z +
      M * ((u z)^2 + (divergence C u z)^2) := by
  let H := χ z • realGrad u z
  let p := u z • ((2:ℝ) • realGrad χ z)
  have hc : realGrad (ctest χ u) z = χ z • (H + p) := by
    funext j
    have hh := hχ.smooth.differentiable (by simp) z
    have hj := hu.differentiable (by simp) z
    unfold ctest realGrad
    rw [fderiv_fun_mul (hh.fun_mul hh) hj,fderiv_fun_mul hh hh]
    simp only [H,p,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realGrad,add_apply,smul_apply]
    ring
  have he : firstResidual C u (ctest χ u) z =
      (H+p) ⬝ᵥ (C z *ᵥ H + (0:Vec4)) + χ z^2 * u z * divergence C u z := by
    rw [firstResidual,hc,smul_dotProduct,smul_eq_mul,add_zero]
    simp only [H,ctest,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,pow_two]
  have herr : errorTerm a (C z) p 0 = (u z)^2 * crossSq C χ z := by
    simp only [errorTerm,p,crossSq,Matrix.mulVec_smul,add_zero,dotProduct_zero,
      mul_zero,sub_zero,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  have hc' : 0 ≤ crossSq C χ z := by
    unfold crossSq dotProduct
    exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hl := complete_square ha hel H p 0 j
  rw [herr] at hl
  rw [he]
  change a^2 * (H j)^2 ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_right hm
      (add_nonneg (sq_nonneg (u z)) (sq_nonneg (divergence C u z))),
    mul_nonneg hc' (sq_nonneg (divergence C u z)),
    mul_nonneg (mul_nonneg ha.le (sq_nonneg (χ z))) (sq_nonneg (u z + divergence C u z))]

#print axioms test_identity
#print axioms cacc_point
end PolarVolumes.LocalLift.Sobolev

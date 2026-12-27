import Results.CWeakIBP
import Results.CTestLift
import Results.CWeakSection
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore Transverse Input
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 260000

open Schauder.Newton.Affine (ibp1)
variable {V : Set Z} {θ f : Z → ℝ} {C : Z → Matrix Idx Idx ℝ}

lemma Test.auxiliary (h : Test V θ) (hc : SmoothCoeff V C) (i j : Idx) :
    Test V (fun z => realGrad θ z i * C z i j) := by
  have ht := h.partial i
  refine ⟨?_, ht.compact.mul_right, tsupport_mul_subset_left.trans ht.inside⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (fun z => realGrad θ z i)
  · exact ht.smooth.contDiffAt.mul (hc x (ht.inside hx) i j)
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
  have hy' : realGrad θ y i = 0 := by
    by_contra hn
    exact hy (subset_tsupport _ hn)
  exact (congrArg (· * C y i j) hy').trans (zero_mul _)

/-- A local classical jet may be paired directly with the weak first jet
having its mass. No smooth approximation in a Hölder norm enters. -/
theorem weak_jet_divergence (hc : SmoothCoeff V C) (ho : IsOpen V)
    (hf : ContDiffOn ℝ 2 f V) (hθ : Test V θ)
    {v : Scalar V} {g : Idx → Scalar V} (hm : ⇑v =ᵐ[volume.restrict V] f)
    (hw : WeakFirst v g) :
    (∫ z in V, θ z * divergence C f z) =
      -∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * g j z := by
  have h (z : Z) (hz : z ∈ V) : ContDiffAt ℝ 2 f z := hf.contDiffAt (ho.mem_nhds hz)
  have hflux (i : Idx) (z : Z) (hz : z ∈ V) : ContDiffAt ℝ 1 (flux C f i) z := by
    unfold flux Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro j _
    exact ((hc z hz i j).of_le (m:=1) (by simp)).mul
      (((h z hz).fderiv_right (m:=1) (by norm_num)).clm_apply (contDiffAt_const (c:=axis j)))
  have hi (i : Idx) : IntegrableOn (fun z => θ z * realGrad (flux C f i) z i) V := by
    apply Integrable.integrableOn
    apply hθ.mul_integrable
    intro z hz
    exact ((((hflux i z hz).fderiv_right (m:=0) (by simp)).clm_apply
      (contDiffAt_const (c:=axis i))).continuousAt.continuousWithinAt)
  have hj (i j : Idx) : IntegrableOn
      (fun z => (realGrad θ z i * C z i j) * realGrad f z j) V := by
    apply Integrable.integrableOn
    apply (hθ.auxiliary hc i j).mul_integrable
    intro z hz
    exact (((h z hz).fderiv_right (m:=0) (by simp)).clm_apply
        (contDiffAt_const (c:=axis j))).continuousAt.continuousWithinAt
  have e (i j : Idx) : (∫ z in V, (realGrad θ z i * C z i j) * g j z) =
      ∫ z in V, (realGrad θ z i * C z i j) * realGrad f z j := by
    have ht := hθ.auxiliary hc i j
    rw [hw _ ht j, ibp1 ht ho (f:=f) (fun z hz => (h z hz).of_le (by norm_num)) j]
    apply congrArg Neg.neg
    exact integral_congr_ae (hm.mono fun _ he => congrArg (_ * ·) he)
  simp only [divergence,Finset.mul_sum,e]
  rw [integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ibp1 hθ ho (hflux i) i,← integral_finsetSum _ (fun j _ => hj i j)]
  simp only [flux,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

#print axioms Test.auxiliary
#print axioms weak_jet_divergence
end PolarVolumes.LocalLift.Sobolev

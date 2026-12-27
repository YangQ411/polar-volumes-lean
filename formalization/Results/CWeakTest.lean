import Results.CWeakPair
import Results.CWeakMass
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

theorem weak_vector {f : Scalar V} {g : Idx → Scalar V} (h : WeakFirst f g)
    {θ : Z → ℝ} (ht : Test V θ) (p : Idx → ℝ) :
    (∫ z in V, θ z * (p ⬝ᵥ (fun i => g i z))) =
       -∫ z in V, (p ⬝ᵥ realGrad θ z) * f z := by
  have h₁ (i : Idx) : IntegrableOn (fun z => p i * (θ z * g i z)) V :=
    (ht.memLp.integrable_mul (Lp.memLp (g i))).const_mul _
  have h₂ (i : Idx) : IntegrableOn (fun z => p i * (realGrad θ z i * f z)) V :=
    ((ht.partial i).memLp.integrable_mul (Lp.memLp f)).const_mul _
  simp only [dotProduct,Finset.mul_sum,Finset.sum_mul,mul_assoc,
    mul_left_comm (θ _) (p _)]
  rw [integral_finsetSum _ (fun i _ => h₁ i),integral_finsetSum _ (fun i _ => h₂ i)]
  simp only [integral_const_mul,h _ ht,mul_neg,Finset.sum_neg_distrib]

lemma form_integral (ho : IsOpen V) (hc : SmoothCoeff V a) {θ : Z → ℝ}
    (ht : Test V θ) (g : Idx → Scalar V) :
    (∫ z in V, realGrad θ z ⬝ᵥ (a z *ᵥ (fun i => g i z))) =
      ∑ i, ∑ j, ∫ z in V, (realGrad θ z i * a z i j) * g j z := by
  have hj (i j : Idx) : IntegrableOn
      (fun z => (realGrad θ z i * a z i j) * g j z) V :=
    ((ht.partial i).mem (a:=fun z => a z i j)
      (fun z hz => (hc z hz i j).continuousAt.continuousWithinAt) ho).integrable_mul
      (Lp.memLp (g j))
  have hi (i : Idx) := integrable_finsetSum Finset.univ (fun j _ => hj i j)
  simp only [mulVec,dotProduct,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hj i j)

lemma F_test (hs : S.PosDef) (hρ : 0 < ρ) (x₀ : E)
    {θ : Z → ℝ} (ht : Test V θ) : Test (F x₀ S ρ '' V) (θ ∘ back x₀ S ρ) := by
  have hc := (show IsCompact (tsupport θ) from ht.compact).image (F_smooth x₀ S ρ).continuous
  have he : tsupport (θ ∘ back x₀ S ρ) ⊆ F x₀ S ρ '' tsupport θ := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    exact ⟨back x₀ S ρ y,subset_closure (show back x₀ S ρ y ∈ Function.support θ from hy),
      F_right hs hρ x₀ y⟩
  exact ⟨ht.smooth.comp (back_smooth x₀ S ρ),hc.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (Set.image_mono ht.inside)⟩

lemma F_test_grad (hs : S.PosDef) (hρ : 0 < ρ) (x₀ : E)
    {θ : Z → ℝ} (ht : Test V θ) (z : Z) :
    realGrad θ z = changeGrad S ρ (realGrad (θ ∘ back x₀ S ρ) (F x₀ S ρ z)) := by
  have he : θ ∘ back x₀ S ρ ∘ F x₀ S ρ = θ := by
    funext y
    simp [F_left hs hρ x₀ y]
  rw [← F_grad ((F_test hs hρ x₀ ht).smooth.differentiable (by simp) _),Function.comp_assoc,he]

lemma test_restrict {θ G : Z → ℝ} (ht : Test V θ) (hi : V ⊆ D) :
    (∫ z in D, θ z * G z) = ∫ z in V, θ z * G z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [ht.zero z (fun h => hz (hi h)),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [ht.zero z hz,zero_mul])]

lemma restrict_div (ho : IsOpen D) (hc : SmoothCoeff D a) {θ : Z → ℝ} (ht : Test V θ)
    (hi : V ⊆ D) {g : Idx → Scalar D} {v : Scalar D} (h : WeakDiv a g v) :
    (∫ z in V, θ z * v z) =
      -∫ z in V, realGrad θ z ⬝ᵥ (a z *ᵥ (fun i => g i z)) := by
  have hd : Test D θ := ⟨ht.smooth,ht.compact,ht.inside.trans hi⟩
  rw [← test_restrict ht hi,h θ hd, ← form_integral ho hc hd g]
  congr 1
  have he (z : Z) (hz : z ∉ V) : realGrad θ z = 0 := funext fun i => (ht.partial i).zero z hz
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [he z (fun h => hz (hi h)),zero_dotProduct]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [he z hz,zero_dotProduct])]

#print axioms restrict_div
#print axioms weak_vector
end PolarVolumes.Schauder.Newton.Affine
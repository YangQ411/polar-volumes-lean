import Results.SobolevFirst
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u : Z → ℝ}

def SmoothCoeff (V : Set Z) (C : Z → Matrix Idx Idx ℝ) :=
  ∀ z ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) z

def flux (C : Z → Matrix Idx Idx ℝ) (u : Z → ℝ) (i : Idx) (z : Z) :=
  (C z *ᵥ realGrad u z) i

def divergence (C : Z → Matrix Idx Idx ℝ) (u : Z → ℝ) (z : Z) :=
  ∑ i, realGrad (flux C u i) z i

def WeakDiv (C : Z → Matrix Idx Idx ℝ) (g : Idx → Scalar V) (v : Scalar V) : Prop :=
  ∀ θ, Test V θ → (∫ z in V, θ z * v z) =
    -∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * g j z

lemma flux_smooth (hC : SmoothCoeff V C) (hu : ContDiff ℝ ∞ u) (i : Idx)
    (z : Z) (hz : z ∈ V) : ContDiffAt ℝ ∞ (flux C u i) z := by
  unfold flux Matrix.mulVec dotProduct
  apply ContDiffAt.sum
  intro j _
  exact (hC z hz i j).mul ((hu.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiffAt_const (c:=axis j)))

theorem smooth_div (hC : SmoothCoeff V C) (ho : IsOpen V)
    (hu : ContDiff ℝ ∞ u) {θ : Z → ℝ} (hθ : Test V θ) :
    (∫ z in V, θ z * divergence C u z) =
      -∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * realGrad u z j := by
  have hi (i : Idx) : IntegrableOn (fun z => θ z * realGrad (flux C u i) z i) V := by
    apply Integrable.integrableOn
    apply hθ.mul_integrable
    intro z hz
    exact ((((flux_smooth hC hu i z hz).fderiv_right (m:=1) (by simp)).clm_apply
      (contDiffAt_const (c:=axis i))).continuousAt.continuousWithinAt)
  have hj (i j : Idx) : IntegrableOn
      (fun z => (realGrad θ z i * C z i j) * realGrad u z j) V := by
    simp only [mul_assoc]
    apply Integrable.integrableOn
    apply (hθ.partial i).mul_integrable
    intro z hz
    exact ((hC z hz i j).continuousAt.mul
      ((hu.contDiffAt.fderiv_right (m:=1) (by simp)).clm_apply
        (contDiffAt_const (c:=axis j))).continuousAt).continuousWithinAt
  simp only [divergence,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hθ.ibp ho (flux_smooth hC hu i) i,← integral_finsetSum _ (fun j _ => hj i j)]
  simp only [flux,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem weak_div (hC : SmoothCoeff V C) (ho : IsOpen V)
    {u : ℕ → Z → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    {v : Scalar V} {g : Idx → Scalar V}
    {f : ℕ → Scalar V} (hf : Tendsto f atTop (𝓝 v))
    (he : ∀ n, ⇑(f n) =ᵐ[volume.restrict V] divergence C (u n))
    {d : Idx → ℕ → Scalar V} (hd : ∀ i, Tendsto (d i) atTop (𝓝 (g i)))
    (hp : ∀ i n, ⇑(d i n) =ᵐ[volume.restrict V] fun z => realGrad (u n) z i) :
    WeakDiv C g v := by
  intro θ hθ
  refine tendsto_nhds_unique (integral_limit hf he hθ.memLp) ?_
  have hh : Tendsto (fun n => ∑ i, ∑ j, ∫ z in V,
      (realGrad θ z i * C z i j) * realGrad (u n) z j) atTop
      (𝓝 (∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * g j z)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hc : ContinuousOn (fun z => C z i j) V :=
      fun z hz => (hC z hz i j).continuousAt.continuousWithinAt
    exact integral_limit (hd j) (hp j) ((hθ.partial i).mem hc ho)
  exact hh.neg.congr' (Eventually.of_forall fun n => (smooth_div hC ho (hu n) hθ).symm)

#print axioms flux_smooth
#print axioms smooth_div
#print axioms weak_div
end PolarVolumes.LocalLift.Sobolev
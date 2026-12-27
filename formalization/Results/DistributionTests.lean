import Results.NewtonAnnuli
import Results.NewtonIntegral
noncomputable section
namespace PolarVolumes.Schauder.Newton
open MeasureTheory Filter Set
open scoped ContDiff Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
def dirD (v : E) (g : E → ℝ) (x : E) := fderiv ℝ g x v

lemma dir_smooth {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (v : E) :
    ContDiff ℝ ∞ (dirD v g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma dir_compact {g : E → ℝ} (hg : HasCompactSupport g) (v : E) :
    HasCompactSupport (dirD v g) :=
  (hg.fderiv ℝ).comp_left (g := fun L : Grad E => L v) rfl

lemma one_ibp {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : E) :
    (∫ x, f x * dirD v g x) = - ∫ x, dirD v f x * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=v) (f:=f) (g:=g)
    ?_ ?_ ?_ (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  · exact (dir_smooth hf v).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.continuous hc
  · exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (dir_smooth hg v).continuous (dir_compact hc v)
  · exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hc

lemma twice_eq {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v x : E) :
    dirD v (dirD v f) x = fderiv ℝ (fderiv ℝ f) x v v := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold dirD
  rw [fderiv_clm_apply (hh.differentiable (by simp) x) (differentiableAt_const v)]
  simp

def lap (f : E → ℝ) (x : E) := ∑ i : Fin 4,
  dirD (EuclideanSpace.basisFun (Fin 4) ℝ i) (dirD (EuclideanSpace.basisFun (Fin 4) ℝ i) f) x

theorem lap_cont {g : E → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (lap g) :=
  continuous_finsetSum _ (fun _ _ => (dir_smooth (dir_smooth hg _) _).continuous)

theorem lap_compact {g : E → ℝ} (hs : ContDiff ℝ ∞ g) (hg : HasCompactSupport g) :
    HasCompactSupport (lap g) := by
  let A (B : Hess E) := ∑ i : Fin 4, B (EuclideanSpace.basisFun (Fin 4) ℝ i)
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have he : lap g = A ∘ (fderiv ℝ (fderiv ℝ g)) := by
    funext x
    simp only [Function.comp_apply,A,lap,twice_eq hs]
  rw [he]
  exact ((hg.fderiv ℝ).fderiv ℝ).comp_left (g:=A) (by simp [A])

theorem lap_ibp {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : (∫ x, f x * lap g x) = ∫ x, lap f x * g x := by
  simp only [lap,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum,integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [one_ibp hf (dir_smooth hg _) (dir_compact hc _) _,
      one_ibp (dir_smooth hf _) hg hc _,neg_neg]
  · intro i _
    exact (dir_smooth (dir_smooth hf _) _).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hg.continuous hc
  · intro i _
    exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (dir_smooth (dir_smooth hg _) _).continuous (dir_compact (dir_compact hc _) _)

#print axioms lap_ibp
#print axioms lap_compact
end PolarVolumes.Schauder.Newton

import Results.NormalizeSource
import Results.NormalizeCoeff
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 600000

open Matrix MeasureTheory

abbrev Vect := Fin 4 → ℝ
def grad (f : E → ℝ) (x : E) : Vect := fun i => dirD (unit i) f x
def pull (S : M) (ρ : ℝ) (v : Vect) : Vect := ρ • (Sᵀ *ᵥ v)

lemma column (S : M) (i j : Fin 4) : lin S (unit i) j = S j i := by
  have e : (unit i).ofLp = Pi.single i (1:ℝ) := by
    simp [unit,EuclideanSpace.basisFun_apply]
  change (S *ᵥ (unit i).ofLp) j = _
  rw [e,mulVec_single_one]
  rfl

lemma expand (L : E →L[ℝ] ℝ) (x : E) :
    L x = ∑ j, x j * L (unit j) := by
  have h : ∑ j, x j • unit j = x := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  exact (congrArg L h.symm).trans (by simp [map_sum])

lemma grad_comp {f : E → ℝ} {x₀ x : E} {S : M} {ρ : ℝ}
    (hf : DifferentiableAt ℝ f (T x₀ S ρ x)) :
    grad (f ∘ T x₀ S ρ) x = pull S ρ (grad f (T x₀ S ρ x)) := by
  funext i
  change fderiv ℝ (f ∘ T x₀ S ρ) x (unit i) = _
  rw [fderiv_comp _ hf (derivative x₀ x S ρ).differentiableAt,
    (derivative x₀ x S ρ).fderiv,ContinuousLinearMap.comp_apply,smul_apply,map_smul]
  rw [expand _ (lin S (unit i))]
  simp only [column,pull,Pi.smul_apply,mulVec,dotProduct,transpose_apply,grad,dirD]

lemma pair {S : M} (hs : S.PosDef) (ρ : ℝ) (a : M) (p q : Vect) :
    pull S ρ p ⬝ᵥ ((S⁻¹ * a * S⁻¹) *ᵥ pull S ρ q) = ρ^2 * (p ⬝ᵥ (a *ᵥ q)) := by
  have ht : Sᵀ = S := by simpa using hs.isHermitian.eq
  have hu := isUnit_iff_ne_zero.mpr hs.det_pos.ne'
  unfold pull
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mulVec_mulVec, ht, Matrix.mul_assoc (S⁻¹ * a), Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one, ← vecMul_transpose S p, ht, ← dotProduct_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  ring

def inv (x₀ : E) (S : M) (ρ : ℝ) (y : E) := ρ⁻¹ • lin S⁻¹ (y - x₀)

variable {S : M} {ρ : ℝ}

lemma inv_T (hs : S.PosDef) (hρ : 0 < ρ) (x₀ x : E) :
    inv x₀ S ρ (T x₀ S ρ x) = x := by
  rw [inv,T,chart,add_sub_cancel_left,cancel hs,inv_smul_smul₀ hρ.ne']

lemma T_inv (hs : S.PosDef) (hρ : 0 < ρ) (x₀ x : E) :
    T x₀ S ρ (inv x₀ S ρ x) = x := by
  rw [inv,T,chart,smul_inv_smul₀ hρ.ne']
  have h := cancel hs.inv (x - x₀)
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_pos.ne')] at h
  rw [h]
  abel

lemma inv_smooth (x₀ : E) (S : M) (ρ : ℝ) : ContDiff ℝ ∞ (inv x₀ S ρ) :=
  (contDiff_const (c:=ρ⁻¹)).smul ((lin S⁻¹).contDiff.comp
    (contDiff_id.sub (contDiff_const (c:=x₀))))

structure TestOn (D : Set E) (ψ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  inside : tsupport ψ ⊆ D

lemma push_test {D : Set E} {ψ : E → ℝ} (hs : S.PosDef) (hρ : 0 < ρ) (x₀ : E)
    (hp : TestOn D ψ) : TestOn (T x₀ S ρ '' D) (ψ ∘ inv x₀ S ρ) := by
  have ht : Continuous (T x₀ S ρ) := continuous_iff_continuousAt.mpr
    (fun x => (derivative x₀ x S ρ).continuousAt)
  have hc := (show IsCompact (tsupport ψ) from hp.compact).image ht
  have he : tsupport (ψ ∘ inv x₀ S ρ) ⊆ T x₀ S ρ '' tsupport ψ := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    exact ⟨inv x₀ S ρ y,subset_closure (show inv x₀ S ρ y ∈ Function.support ψ from hy),
      T_inv hs hρ x₀ y⟩
  exact ⟨hp.smooth.comp (inv_smooth x₀ S ρ),hc.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (Set.image_mono hp.inside)⟩

lemma test_grad {ψ : E → ℝ} (hs : S.PosDef) (hρ : 0 < ρ) (x₀ x : E)
    (hp : ContDiff ℝ ∞ ψ) :
    grad ψ x = pull S ρ (grad (ψ ∘ inv x₀ S ρ) (T x₀ S ρ x)) := by
  have he : ψ ∘ inv x₀ S ρ ∘ T x₀ S ρ = ψ := by
    funext y
    simp [inv_T hs hρ]
  rw [← grad_comp ((hp.comp (inv_smooth x₀ S ρ)).differentiable (by simp) _),
    Function.comp_assoc,he]

#print axioms push_test
#print axioms test_grad
#print axioms grad_comp
#print axioms pair
end PolarVolumes.Schauder.Newton.Affine
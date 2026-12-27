import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
noncomputable section
namespace PolarVolumes.Lifted
open Filter ContinuousLinearMap
open scoped Topology
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The change in the determinant ratio of a two by two perturbation has
linear and quadratic terms. The mean constraint is carried in the target Y. -/
def defect (l : Z → Z) (T : X →L[ℝ] Z) (B : X →L[ℝ] X →L[ℝ] Z)
    (out : Z →L[ℝ] Y) (M : X →L[ℝ] Y) (z : ℝ × X) :=
  out (l (T z.2 + B z.2 z.2) - T z.2) + z.1 • M z.2

theorem defect_strict (l : Z → Z) (T : X →L[ℝ] Z) (B : X →L[ℝ] X →L[ℝ] Z)
    (out : Z →L[ℝ] Y) (M : X →L[ℝ] Y)
    (hl : HasStrictFDerivAt (𝕜:=ℝ) l (ContinuousLinearMap.id ℝ Z) 0) :
    HasStrictFDerivAt (𝕜:=ℝ) (defect l T B out M) 0 0 := by
  have q : HasStrictFDerivAt (𝕜:=ℝ) (fun x => B x x) 0 0 := by
    apply (B.hasStrictFDerivAt.clm_apply (hasStrictFDerivAt_id (𝕜:=ℝ) (0:X))).congr_fderiv
    simp
  have g : HasStrictFDerivAt (𝕜:=ℝ) (fun x => T x + B x x) T 0 := by
    simpa using! T.hasStrictFDerivAt.add q
  have hh : HasStrictFDerivAt (𝕜:=ℝ) l (ContinuousLinearMap.id ℝ Z) (T 0 + B 0 0) := by simpa using hl
  have h := (hh.comp 0 g).sub (T.hasStrictFDerivAt (x:=0))
  have hs : HasStrictFDerivAt (𝕜:=ℝ) (fun z : ℝ × X => z.2) (snd ℝ ℝ X) 0 := hasStrictFDerivAt_snd
  have hf : HasStrictFDerivAt (𝕜:=ℝ) (fun z : ℝ × X => z.1) (fst ℝ ℝ X) 0 := hasStrictFDerivAt_fst
  refine ((out.hasStrictFDerivAt.comp 0 (h.comp 0 hs)).add
    (hf.smul (M.hasStrictFDerivAt.comp 0 hs))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  simp

theorem local_branch [CompleteSpace X] (A : X ≃L[ℝ] Y) (b : Y)
    (R : ℝ × X → Y) (h0 : R 0 = 0) (h : HasStrictFDerivAt (𝕜:=ℝ) R 0 0) :
    ∃ k : ℝ → X, k 0 = 0 ∧ ContinuousAt k 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), A (k t) + R (t,k t) + t • b = 0) ∧
      ∀ᶠ z : ℝ × X in 𝓝 0, A z.2 + R z + z.1 • b = 0 → z.2 = k z.1 := by
  let F (z : ℝ × X) := (z.1,z.2 + A.symm (R z))
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × X)
  have hf : HasStrictFDerivAt (𝕜:=ℝ) F (I : (ℝ × X) →L[ℝ] (ℝ × X)) 0 := by
    have h1 : HasStrictFDerivAt (𝕜:=ℝ) (fun z : ℝ × X => z.1) (fst ℝ ℝ X) 0 := hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (𝕜:=ℝ) (fun z : ℝ × X => z.2) (snd ℝ ℝ X) 0 := hasStrictFDerivAt_snd
    refine (h1.prodMk (h2.add (A.symm.toContinuousLinearMap.hasStrictFDerivAt.comp 0 h))).congr_fderiv ?_
    ext z <;> simp [I]
  let J := hf.localInverse F I 0
  let ray (s : ℝ) : ℝ × X := (s,A.symm (-(s • b)))
  have e : ray 0 = F 0 := by simp [ray,F,h0]
  have hr : Tendsto ray (𝓝 0) (𝓝 (F 0)) := by
    rw [← e]
    exact (by unfold ray; fun_prop : Continuous ray).continuousAt
  have je : J (ray 0) = 0 := by rw [e]; exact hf.localInverse_apply_image
  refine ⟨fun t => (J (ray t)).2,congrArg Prod.snd je,
    (hf.localInverse_continuousAt.comp_of_eq (by unfold ray; fun_prop : ContinuousAt ray 0) e).snd,?_,?_⟩
  · filter_upwards [hr.eventually hf.eventually_right_inverse] with s hs
    have hx : (J (ray s)).1 = s := congrArg Prod.fst hs
    have hy : (J (ray s)).2 + A.symm (R (J (ray s))) = A.symm (-(s • b)) := congrArg Prod.snd hs
    have hv := congrArg A hy
    rw [map_add,A.apply_symm_apply,A.apply_symm_apply] at hv
    rw [show (s,(J (ray s)).2) = J (ray s) from Prod.ext hx.symm rfl] 
    exact add_eq_zero_iff_eq_neg.mpr hv
  · filter_upwards [hf.eventually_left_inverse] with z hz he
    have ee : F z = ray z.1 := by
      refine Prod.ext ?_ ?_
      · rfl
      apply A.injective
      change A (z.2 + A.symm (R z)) = A (A.symm (-(z.1 • b)))
      rw [map_add,A.apply_symm_apply,A.apply_symm_apply]
      exact add_eq_zero_iff_eq_neg.mp he
    change J (F z) = z at hz
    rw [ee] at hz
    exact congrArg Prod.snd hz.symm

#print axioms defect_strict
#print axioms local_branch
end PolarVolumes.Lifted

import Results.WeakPathOperator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse
open scoped ContDiff Topology Matrix

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def increment (A : PolyCore.Mat) (H : Gap.I → Gap.I → X →L[ℝ] ℝ)
    (k d : X →L[ℝ] ℝ) (t : ℝ) (u : X) :=
  Real.log ((A + Matrix.of fun i j => H i j u).det) - Real.log A.det + 3*t*k u - d u

set_option maxHeartbeats 1400000 in
/-- Strict derivative in any normed space with continuous Hessian evaluations.
This statement is pointwise in the base and uses no inverse in a function space. -/
theorem logdet_increment (A : PolyCore.Mat) (hA : 0 < A.det)
    (H : Gap.I → Gap.I → X →L[ℝ] ℝ) (k d : X →L[ℝ] ℝ) (t : ℝ) :
    ∃ L : X →L[ℝ] ℝ, HasStrictFDerivAt (increment A H k d t) L 0 ∧
      (∀ u, L u = (A⁻¹ * Matrix.of (fun i j => H i j u)).trace + 3*t*k u - d u) ∧
      ∀ᶠ u in 𝓝 0, 0 < (A + Matrix.of (fun i j => H i j u)).det := by
  let a := fun i j u => A i j + H i j u
  have h (i j) : HasStrictFDerivAt (a i j) (H i j) (0 : X) :=
    (H i j).hasStrictFDerivAt.const_add _
  let g := fun u => (A + Matrix.of (fun i j => H i j u)).det
  have g0 : g 0 = A.det := by simp [g, Matrix.det_fin_two]
  have eq : g = fun u => a 0 0 u * a 1 1 u - a 0 1 u * a 1 0 u := by
    funext u
    simp [g,a,Matrix.det_fin_two]
  have dg := ((h 0 0).fun_mul (h 1 1)).sub ((h 0 1).fun_mul (h 1 0))
  simp only [Pi.sub_def,← eq] at dg
  have h0 : 0 < g 0 := g0.symm ▸ hA
  have dl := ((((dg.log h0.ne').sub_const (Real.log A.det)).add
    (k.hasStrictFDerivAt.const_mul (3*t))).sub d.hasStrictFDerivAt)
  refine ⟨_,dl,?_,dg.hasFDerivAt.continuousAt.eventually (lt_mem_nhds h0)⟩
  intro u
  simp [g0,a,Matrix.inv_def,Matrix.adjugate_fin_two,Matrix.trace,
    Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_two,Ring.inverse_eq_inv]
  ring

theorem path_linearization {K : Set Plane} {φ : Plane → ℝ} {p : Plane → Plane}
    {D : tests → Model.L K ℝ} (h : PullbackOperator K φ p D)
    (hp : Gap.Positive φ) (hφ : ContDiff ℝ ∞ φ) (u : tests) (t c : ℝ) :
    ∀ᵐ x ∂(volume : Measure Plane), ∃ L : ℝ →L[ℝ] ℝ,
      HasStrictFDerivAt (increment (Gap.hm φ x)
        (fun i j => Gap.hm (u.val ∘ p) x i j • ContinuousLinearMap.id ℝ ℝ)
        (u.val (p x) • ContinuousLinearMap.id ℝ ℝ) (c • ContinuousLinearMap.id ℝ ℝ) t) L 0 ∧
      L 1 = D u (p x) + 3*t*u.val (p x) - c := by
  filter_upwards [h u] with x hx
  have hh : Gap.Hess φ x 1 0 = Gap.Hess φ x 0 1 := Gap.commute hφ x 0 1
  have hA : 0 < (Gap.hm φ x).det := by
    rw [Matrix.det_fin_two]
    simp only [Gap.hm,Matrix.of_apply,hh,← sq]
    exact (Gap.positive_det hφ hp x).2
  obtain ⟨L,hl,he,_⟩ := logdet_increment _ hA
    (fun i j => Gap.hm (u.val ∘ p) x i j • ContinuousLinearMap.id ℝ ℝ)
    (u.val (p x) • ContinuousLinearMap.id ℝ ℝ) (c • ContinuousLinearMap.id ℝ ℝ) t
  refine ⟨L,hl,?_⟩
  rw [he,hx]
  simp
  rfl

#print axioms logdet_increment
#print axioms path_linearization
end PolarVolumes.Linearization.Model

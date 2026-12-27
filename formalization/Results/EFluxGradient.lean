import Results.DGeoInterior
import Results.EPathEquation
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

def move (G : Plane → Plane) (q : Plane) := q + G q

lemma move_jacobian (p G : Plane → Plane) (x : Plane)
    (hp : DifferentiableAt ℝ p x) (hg : DifferentiableAt ℝ G (p x)) :
    jacobian (move G ∘ p) x =
      (1 + planarDiv G (p x) + (entries (fderiv ℝ G (p x))).det) * jacobian p x := by
  have he : HasFDerivAt (move G) (ContinuousLinearMap.id ℝ Plane + fderiv ℝ G (p x)) (p x) :=
    (hasFDerivAt_id _).add hg.hasFDerivAt
  rw [jacobian,(he.comp x hp.hasFDerivAt).fderiv]
  change LinearMap.det (((ContinuousLinearMap.id ℝ Plane + fderiv ℝ G (p x)).toLinearMap).comp
    (fderiv ℝ p x).toLinearMap) = _ * (fderiv ℝ p x).det
  rw [LinearMap.det_comp]
  congr 1
  rw [← LinearMap.det_toMatrix']
  change (entries (ContinuousLinearMap.id ℝ Plane + fderiv ℝ G (p x))).det = _
  rw [entries_add]
  have hi : entries (ContinuousLinearMap.id ℝ Plane) = 1 := by
    change LinearMap.toMatrix' (LinearMap.id : Plane →ₗ[ℝ] Plane) = 1
    simp
  rw [hi]
  change _ = 1 + (entries (fderiv ℝ G (p x))).trace + _
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  <;> ring

lemma gradient_increment {K : Set Plane} {f : Plane → ℝ} {p : Plane → Plane}
    (P : Primal K f p) (u : Plane → ℝ) (x : Plane)
    (hu : DifferentiableAt ℝ u (p x)) :
    HasFDerivAt (fun t => f t + u (p t))
      (cot (p x + fderiv ℝ p x (baseGrad u (p x)))) x := by
  have g : ∀ᶠ y in 𝓝 x, HasFDerivAt f ((cotL ∘ p) y) y :=
    Eventually.of_forall P.grad
  have hs (a b : Plane) : dot (fderiv ℝ p x a) b = dot (fderiv ℝ p x b) a :=
    second_derivative_symmetric_of_eventually_of_real g
      (cotL.hasFDerivAt.comp x (P.jac x).hasFDerivAt) a b
  refine ((P.grad x).add (hu.hasFDerivAt.comp x (P.jac x).hasFDerivAt)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,cot_apply,cot_apply,baseGrad_eq]
  rw [show dot (p x + fderiv ℝ p x (baseGrad u (p x))) y =
      dot (p x) y + dot (fderiv ℝ p x (baseGrad u (p x))) y by simp [dot]; ring, hs]
  simp [dot,dotProduct,Fin.sum_univ_two]
  <;> ring

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

include hv dk hd in
theorem flux_gradient (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (b : ℝ) (u : A.TwoSpace α) (H : Genuine v z A) (ha : 0 < α) (x : Plane) :
    HasFDerivAt (fun t => U.ψ t - b + jetValue u (U.q t))
      (cot (move (baseFlux (invM v F z k) (jetValue u)) (U.q x))) x := by
  have he : fderiv ℝ U.g (U.q x) = Weight.M v F z (fderiv ℝ k) (U.q x) := by
    rw [hU,Weight.hessian v F z k hv dk _ (U.mem x)]
  rw [move,baseFlux,label_inverse v F z hv k hd _ (U.mem x),← he,
    entries,Weight.inverse_legendre,LinearMap.toMatrix'_mulVec]
  exact gradient_increment (U.primal.shift b) _ x
    ((H.interior_c2 hv u ha (U.mem x)).differentiableAt (by simp))

#print axioms move_jacobian
#print axioms gradient_increment
#print axioms flux_gradient
end PolarVolumes.LocalLift

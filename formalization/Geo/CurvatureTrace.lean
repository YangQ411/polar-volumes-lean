import Geo.CurvatureComm
noncomputable section
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Levi Levi.Kaehler
open scoped Topology ContDiff Matrix ComplexOrder
open Filter
namespace Geo
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3200

namespace Curvature
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : E → E →L[ℝ] E →L[ℝ] E} {B : F → F →L[ℝ] F →L[ℝ] F}
  {L : E → F} {p : E}


theorem trace [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hc : DifferentiableAt ℝ C p) (hl : ContDiffAt ℝ ∞ L p) (hb : DifferentiableAt ℝ B (L p))
    (hinv : (fderiv ℝ L p).IsInvertible)
    (flat : ∀ x y : F, ∃ A : F →ₗ[ℝ] F,
      (∀ w, A w = Fwd.Warp.curve (fun z u v => B z u v) (L p) w x y) ∧
      LinearMap.trace ℝ F A = 0)
    (he : ∀ᶠ q in 𝓝 p, ∀ u v, fderiv ℝ L q (C q u v) = fderiv ℝ (fderiv ℝ L) q u v +
      B (L q) (fderiv ℝ L q u) (fderiv ℝ L q v)) (a b : E) :
    ∃ K : E →ₗ[ℝ] E, (∀ u, K u = Fwd.Warp.curve (fun z x y => C z x y) p u a b) ∧
      LinearMap.trace ℝ E K = 0 := by
  obtain ⟨e,et⟩ := hinv
  obtain ⟨A,hA,tr⟩ := flat (fderiv ℝ L p a) (fderiv ℝ L p b)
  let d := e.toLinearEquiv.toLinearMap
  let g := e.symm.toLinearEquiv.toLinearMap.comp A
  refine ⟨g.comp d,?_,?_⟩
  · intro u
    have ht (v) : e v = fderiv ℝ L p v := DFunLike.congr_fun et v
    apply e.injective
    change e (e.symm (A (e u))) = e _
    rw [e.apply_symm_apply,ht,ht,hA]
    exact (commute hc hl hb he u a b).symm
  · rw [LinearMap.trace_comp_comm']
    have eq : d.comp g = A := LinearMap.ext fun v => e.apply_symm_apply (A v)
    rwa [eq]
end Curvature
end Geo
#print axioms Geo.Curvature.trace

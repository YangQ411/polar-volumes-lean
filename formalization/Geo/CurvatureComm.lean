import Geo.CurvatureDerivative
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

theorem commute (hc : DifferentiableAt ℝ C p) (hl : ContDiffAt ℝ ∞ L p)
    (hb : DifferentiableAt ℝ B (L p))
    (he : ∀ᶠ q in 𝓝 p, ∀ u v, fderiv ℝ L q (C q u v) = fderiv ℝ (fderiv ℝ L) q u v +
      B (L q) (fderiv ℝ L q u) (fderiv ℝ L q v)) (x y w : E) :
    let T := fderiv ℝ L p
    T (Fwd.Warp.curve (fun z u v => C z u v) p x y w) =
      Fwd.Warp.curve (fun z u v => B z u v) (L p) (T x) (T y) (T w) := by
  have h1 := hl.fderiv_right (m := ∞) (by simp)
  have s := hl.isSymmSndFDerivAt (by simp)
  have t := h1.isSymmSndFDerivAt (by simp)
  have h := differentiate hc hl hb he x y w
  have k := differentiate hc hl hb he y x w
  have a := he.self_of_nhds
  dsimp only [Fwd.Warp.curve] at h k ⊢
  rw [map_sub,map_add,map_sub,a x (C p y w),a y (C p x w),a y w,a x w,map_add,map_add,
    eq_sub_of_add_eq h,eq_sub_of_add_eq k,s x y,t x y]
  abel
end Curvature
end Geo
#print axioms Geo.Curvature.commute

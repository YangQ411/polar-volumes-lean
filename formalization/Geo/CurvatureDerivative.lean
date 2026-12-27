import Geo.CurvatureProbe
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

theorem differentiate (hc : DifferentiableAt ℝ C p) (hl : ContDiffAt ℝ ∞ L p)
    (hb : DifferentiableAt ℝ B (L p))
    (he : ∀ᶠ q in 𝓝 p, ∀ u v, fderiv ℝ L q (C q u v) = fderiv ℝ (fderiv ℝ L) q u v +
      B (L q) (fderiv ℝ L q u) (fderiv ℝ L q v)) (x y w : E) :
    let T := fderiv ℝ L
    let S := fderiv ℝ T
    T p (fderiv ℝ (fun z => C z y w) p x) + S p x (C p y w) =
    fderiv ℝ S p x y w +
      (B (L p) (T p y) (S p x w) + (B (L p) (S p x y) (T p w) +
      fderiv ℝ (fun z => B z (T p y) (T p w)) (L p) (T p x))) := by
  have h0 := hl.differentiableAt (by simp)
  have h1 := hl.fderiv_right (m := ∞) (by simp)
  have h2 := (h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 := h1.differentiableAt (by simp)
  have cnt (v : E) := hasFDerivAt_const (𝕜:=ℝ) v p
  have vel (v : E) := h3.hasFDerivAt.clm_apply (cnt v)
  have hC := (hc.hasFDerivAt.clm_apply (cnt y)).clm_apply (cnt w)
  have lhs := h3.hasFDerivAt.clm_apply hC
  have dS := (h2.hasFDerivAt.clm_apply (cnt y)).clm_apply (cnt w)
  have dB := ((hb.hasFDerivAt.comp p h0.hasFDerivAt).clm_apply (vel y)).clm_apply (vel w)
  have rhs := (dS.add dB).congr_of_eventuallyEq
    (show (fun z => fderiv ℝ L z (C z y w)) =ᶠ[𝓝 p] _ from he.mono fun z hz => hz y w)
  have eq := DFunLike.congr_fun (lhs.unique rhs) x
  have dF := (hb.hasFDerivAt.clm_apply (hasFDerivAt_const (fderiv ℝ L p y) (L p))).clm_apply
    (hasFDerivAt_const (fderiv ℝ L p w) (L p))
  dsimp only
  rw [hC.fderiv,dF.fderiv]
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,ContinuousLinearMap.zero_apply,
    map_zero,zero_add,add_zero] using eq
end Curvature
end Geo
#print axioms Geo.Curvature.differentiate

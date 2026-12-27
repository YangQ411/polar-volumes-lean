import Geo.ForwardKoszul
import Geo.ForwardLink
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000

section change
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {H : Metric E} {G : Metric F} {z : E} {L : E → F}

structure Pull (H : Metric E) (G : Metric F) (L : E → F) (z : E) : Prop where
  src : MetricAt H z
  dst : MetricAt G (L z)
  smooth : ContDiffAt ℝ ∞ L z
  invert : (fderiv ℝ L z).IsInvertible
  isometry : ∀ᶠ p in 𝓝 z, ∀ u v, G (L p) (fderiv ℝ L p u) (fderiv ℝ L p v) = H p u v

namespace Pull
variable (h : Pull H G L z)

include h in
theorem deriv (u v w : E) :
    let T := fderiv ℝ L z
    let S := fderiv ℝ (fderiv ℝ L) z
    fderiv ℝ H z u v w = fderiv ℝ G (L z) (T u) (T v) (T w) +
      G (L z) (S u v) (T w) + G (L z) (T v) (S u w) := by
  have h0 := h.smooth.differentiableAt (by simp)
  have h1 := (h.smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have h2 := (h.dst.smooth.differentiableAt (by simp)).hasFDerivAt.comp z h0.hasFDerivAt
  have h3 (v : E) := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have d := ((h2.clm_apply (h3 v)).clm_apply (h3 w)).congr_of_eventuallyEq
    (show (fun p => H p v w) =ᶠ[𝓝 z] _ from h.isometry.mono fun p e => (e v w).symm)
  dsimp only
  rw [← dmetric (h.src.smooth.differentiableAt (by simp)),d.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add,add_zero]
  abel

include h in
theorem conn (u v : E) :
    let T := fderiv ℝ L z
    fderiv ℝ L z (levi H z u v) = fderiv ℝ (fderiv ℝ L) z u v +
      levi G (L z) (T u) (T v) := by
  let T := fderiv ℝ L z
  let S := fderiv ℝ (fderiv ℝ L) z
  have s (x y) : S x y = S y x :=
    (h.smooth.of_le (m:=2) (by simp)).isSymmSndFDerivAt (by simp) _ _
  have onto : Function.Surjective (fderiv ℝ L z) := by
    obtain ⟨e,he⟩ := h.invert
    rw [← he]
    exact e.surjective
  apply h.dst.eq_of_pair
  intro w
  obtain ⟨t,rfl⟩ := onto w
  rw [h.isometry.self_of_nhds,pairLevi h.src.pos,map_add (G (L z)),add_apply,pairLevi h.dst.pos,
    h.deriv u v t,h.deriv v u t,h.deriv t u v]
  change _ = G (L z) (S u v) (T t) + _
  rw [s v u,s t u,s t v,h.dst.sym.self_of_nhds (T v) (S u t)]
  ring
end Pull
end change
end Geo.Forward
#print axioms Geo.Forward.Pull.conn

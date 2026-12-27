import Geo.CurvatureTrace
noncomputable section
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Levi Levi.Kaehler
open scoped Topology ContDiff Matrix ComplexOrder
open Filter
namespace Geo
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3200

private theorem reshuffle {E : Type} [AddCommGroup E] (a b c d : E) :
    a + c - (b + d) = a - b + c - d := by abel

theorem curvature {C : Fwd.Warp.Conn (ℝ × Domain)} {p : ℝ × Domain}
    {L : ℝ × Domain → W} {f : W → ℝ} (hc : ContDiffAt ℝ ∞ C p)
    (hl : ContDiffAt ℝ ∞ L p) (hinv : (fderiv ℝ L p).IsInvertible)
    (hf : ContDiffAt ℝ ∞ f (L p)) (hp : ∀ᶠ w in 𝓝 (L p), (matrix f w).PosDef)
    (hr : RicciFlat f (L p))
    (he : ∀ᶠ q in 𝓝 p, ∀ u v, fderiv ℝ L q (C q u v) =
      fderiv ℝ (fderiv ℝ L) q u v +
      Christoffel (matrix f) (L q) (fderiv ℝ L q u) (fderiv ℝ L q v)) :
    Fwd.Warp.RicciFlat C p := by
  apply Curvature.trace (hc.differentiableAt (by simp)) hl
    (Curvature.diff hf hp.self_of_nhds) hinv _ he
  intro a b
  obtain ⟨A,hA,tr⟩ := hr a b
  refine ⟨A,?_,tr⟩
  intro u
  have h4 : ContDiffAt ℝ 4 f (L p) := hf.of_le (by simp)
  rw [hA,constant_twice h4 hp.self_of_nhds,constant_twice h4 hp.self_of_nhds]
  exact reshuffle _ _ _ _
end Geo
#print axioms Geo.curvature

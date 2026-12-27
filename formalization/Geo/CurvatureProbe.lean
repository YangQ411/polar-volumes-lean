import Results.RadialTrace
import Results.RealCurvature
import Fwd.IntrinsicTrace
import Geo.Volume
noncomputable section
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Levi Levi.Kaehler
open scoped Topology ContDiff Matrix ComplexOrder
open Filter
namespace Geo
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3200

namespace Curvature
theorem eval_diff {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {A : D → E →L[ℝ] F} {z : D} (h : ∀ v, DifferentiableAt ℝ (fun x => A x v) z) :
    DifferentiableAt ℝ A z := by
  let b := Module.finBasis ℝ E
  let e : (E →L[ℝ] F) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → F) :=
    { toFun L := fun i => L (b i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hi : Function.Injective e := by
    intro x y he
    have eq : x.toLinearMap = y.toLinearMap := b.ext (fun i => congrFun he i)
    exact ContinuousLinearMap.ext (fun v => LinearMap.congr_fun eq v)
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h1 : DifferentiableAt ℝ (e ∘ A) z := differentiableAt_pi.mpr (fun i => h (b i))
  have h2 := g.toContinuousLinearMap.differentiableAt.comp z h1
  have hh : g.toContinuousLinearMap ∘ (e ∘ A) = A := funext fun v => LinearMap.congr_fun hg (A v)
  rwa [hh] at h2

def symbols (f : W → ℝ) (z : W) : W →L[ℝ] W →L[ℝ] W :=
  let B := LinearMap.mk₂ ℝ (Christoffel (matrix f) z)
    (fun x y w => by rw [Christoffel,gamma_add,Matrix.add_mulVec];rfl)
    (fun c x w => by rw [Christoffel,gamma_smul,Matrix.smul_mulVec];rfl)
    (fun x y w => Matrix.mulVec_add _ _ _)
    (fun c x w => Matrix.mulVec_smul _ _ _)
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

theorem diff {f : W → ℝ} {z : W} (hf : ContDiffAt ℝ ∞ f z) (hp : (matrix f z).PosDef) :
    DifferentiableAt ℝ (symbols f) z :=
  eval_diff (fun x => eval_diff (fun y => christoffel_diff (hf.of_le (by simp)) hp x y))
end Curvature
end Geo
#print axioms Geo.Curvature.diff

import Geo.ForwardAngle
import Linear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3000

open P3A P2B P3
variable {X V : Type} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

omit [IsManifold 𝓘(ℝ,V) ∞ X] in
theorem two (hs : Joint X V) : Smooth2 X V := by
  intro f hf
  have c (i : Fin 3) (j : Circle →* K2) (hj : Continuous j) :
      ∃ c : ℝ, ∀ t, f (j (Circle.exp t)) i = Circle.exp (t*c) := by
    refine rotationSpeed _ ((continuous_apply i).comp (hf.comp (hj.comp Circle.exp.continuous))) ?_ ?_
    · simp
    · intro t u
      simp [Circle.exp_add]
  choose a ha using fun i => c i (MonoidHom.inl Circle Circle)
    (continuous_id.prodMk continuous_const)
  choose b hb using fun i => c i (MonoidHom.inr Circle Circle)
    (continuous_const.prodMk continuous_id)
  intro p
  let A : ℝ × ℝ → E 3 := fun x i => x.1*a i + x.2*b i
  have smoothA : ContDiff ℝ ∞ A := contDiff_pi.mpr fun i =>
    (contDiff_fst.mul contDiff_const).add (contDiff_snd.mul contDiff_const)
  let B := fun y : K2 => (angle p.1.1 y.1,angle p.1.2 y.2)
  have smoothB : ContMDiffAt tmodel 𝓘(ℝ,ℝ × ℝ) ∞ B p.1 :=
    (contMDiffAt_prod_module_iff B).mpr ⟨(smooth_angle _).comp p.1 contMDiffAt_fst,
      (smooth_angle _).comp p.1 contMDiffAt_snd⟩
  have eq (y : K2) : expV (A (B y)) = f y := by
    funext i
    unfold expV
    change Circle.exp ((B y).1*a i+(B y).2*b i) = _
    rw [Circle.exp_add,← ha i,← hb i]
    simp [B,exp_angle,← Pi.mul_apply,← map_mul]
  unfold Joint at hs
  have h := (hs _).comp p (((smoothA.contMDiff _).comp p.1 smoothB |>.comp p contMDiffAt_fst).prodMk
    contMDiffAt_snd)
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg (fun k : T => k • t.2) (eq t.1).symm

end Geo.Forward
#print axioms Geo.Forward.two

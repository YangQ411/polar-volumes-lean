import Geo.ForwardLink
import Linear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3500
set_option maxRecDepth 1000

open P3A P2B P3
variable {X V : Type} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

def angle (s z : Circle) := (s : ℂ).arg + ((z * s⁻¹ : Circle) : ℂ).arg
theorem exp_angle (s z : Circle) : Circle.exp (angle s z) = z := by
  rw [angle,Circle.exp_add,Circle.exp_arg,Circle.exp_arg]
  rw [mul_comm z,←mul_assoc,mul_inv_cancel,one_mul]

theorem smooth_angle (s : Circle) : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ (angle s) s := by
  have harg : ContDiffAt ℝ ∞ Complex.arg 1 := by
    have hlog := (Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
    rw [show Complex.arg = Complex.imCLM ∘ Complex.log by exact funext fun x => (Complex.log_im x).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp _ hlog
  have h : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => ((z*s⁻¹ : Circle) : ℂ)) s :=
    by
      have hm : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z*s⁻¹) s :=
        (contMDiffAt_id (I := 𝓡 1) (x := s)).mul (contMDiffAt_const (c := s⁻¹))
      let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      have q : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
      exact (q _).comp s hm
  have harg' : ContDiffAt ℝ ∞ Complex.arg ((s*s⁻¹ : Circle) : ℂ) := by simpa using harg
  exact (contMDiffAt_const (c:=(s : ℂ).arg)).add (harg'.contMDiffAt.comp s h)

def Joint (X V : Type) [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] : Prop :=
  ContMDiff (𝓘(ℝ,E 3).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun z : E 3 × X => expV z.1 • z.2)

omit [IsManifold 𝓘(ℝ,V) ∞ X] in
theorem translate (hs : Joint X V) (t : T) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun y : X => t • y) := by
  obtain ⟨s,rfl⟩ := expV_surj t
  unfold Joint at hs
  have h : ContMDiff 𝓘(ℝ,V) (𝓘(ℝ,E 3).prod 𝓘(ℝ,V)) ∞ (fun p : X => (s,p)) :=
    (contMDiff_const (c := s)).prodMk contMDiff_id
  have r := hs.comp h
  exact r


end Geo.Forward
#print axioms Geo.Forward.smooth_angle

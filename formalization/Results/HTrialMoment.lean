import Results.HLogGram
import Results.ReebDerivative
import Results.ReebContact
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



open Transfer Flow
def trialField (b : Space) (x : W) : W :=
  fun i => (frequency b (P.weights i) : ℂ) * x i

theorem trial_multiplier (b : Space) (s : ℝ) (m : Vec) :
    χ (compact (flow b (turns s))) m =
      Complex.exp ((s:ℂ) * (frequency b m * Complex.I)) := by
  rw [compact_χ,Transfer.phase]

omit [Fintype ι] in
theorem trial_derivative (b : Space) (a : W) :
    HasDerivAt (fun s : ℝ => P.diagonal (compact (flow b (turns s))) a)
      (Complex.I • trialField P b a) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Patch.diagonal,trial_multiplier,trialField,Pi.smul_apply,smul_eq_mul]
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  convert (h.mul_const ((frequency b (P.weights i) : ℂ)*Complex.I)).cexp.mul_const (a i) using 1
  simp
  ring


theorem moment_axis (w : W) (i : Fin 3) :
    fderiv ℝ (c.choose ∘ P.write) (P.expo w) (P.frame (P.expo w) i) =
      2 * direct (cone z S.potential) (axis i) (logReal w) := by
  have he : (c.choose ∘ P.write) ∘ P.expo = cone z S.potential ∘ logReal := by
    funext y
    exact c.choose_spec.2.2.2.2.1 _ _ (P.expo_character y)
  have ht := ((c.choose_spec.2.2.2.2.2 P _ (P.expo_torus w 2)).1.differentiableAt (by simp))
  have hder := ht.hasFDerivAt.comp w ((P.expo_analytic w).differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hu : fderiv ℝ ((c.choose ∘ P.write) ∘ P.expo) w (Levi.unit i) =
      direct (cone z S.potential) (axis i) (logReal w) := by
    rw [directional hder.differentiableAt,he]
    simp only [Function.comp_apply,real_shift,real_unit,direct]
  rw [hder.fderiv] at hu
  change fderiv ℝ (c.choose ∘ P.write) (P.expo w) (fderiv ℂ P.expo w (Levi.unit i)) = _ at hu
  rw [← P.expo_deriv,two_smul,map_add,map_add,hu,two_mul]

omit [Fintype ι] in
theorem trial_decompose (b : Space) (x : W) :
    trialField P b x = b 0 • P.frame x 0 + b 1 • P.frame x 1 + b 2 • P.frame x 2 := by
  funext i
  simp [trialField,frequency,Patch.frame,Analytic.vector,Complex.real_smul]
  ring

theorem trial_moment (b : Space) (w : W) :
    eta (c.choose ∘ P.write) (P.expo w) ![Complex.I • trialField P b (P.expo w)] =
      2 * ReebSlice.pairing b (gradient (cone z S.potential) (logReal w)) := by
  rw [eta_eq,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg,trial_decompose]
  simp only [map_add,map_smul,smul_eq_mul,moment_axis c P]
  simp [ReebSlice.pairing,gradient]
  ring

end PolarVolumes.Analytic.LinkIntegral

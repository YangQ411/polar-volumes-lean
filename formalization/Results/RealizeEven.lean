import Results.NewtonCoverDescent
import Mathlib.Analysis.SpecialFunctions.Sqrt
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 800000

/-- The anti-radial unit direction at a real nonnegative section. -/
abbrev imagDir (i : Fin 2) := axis (i,1)
def imagPart (i : Fin 2) : Z4 →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj i)

lemma grad_imag (G : Plane → ℝ) (w : Z4) (i : Fin 2)
    (hd : DifferentiableAt ℝ G (y w)) :
    fderiv ℝ (G ∘ y) w (imagDir i) =
      imagPart i w * (baseGrad G (y w) i / 2) := by
  have h := congrFun (gradient_lift G w hd) (i,1)
  simp [realGrad,L,Matrix.mulVec,dotProduct,realVec] at h
  change fderiv ℝ (G ∘ y) w (axis (i,1)) = (w i).im * (baseGrad G (y w) i / 2)
  rw [h]
  ring

theorem even_gradient (G : Plane → ℝ) (w : Z4) (i : Fin 2)
    (hw : (w i).im = 0) (hs : ContDiffAt ℝ 2 G (y w)) :
    baseGrad G (y w) i =
      2 * fderiv ℝ (fderiv ℝ (G ∘ y)) w (imagDir i) (imagDir i) := by
  let b := fun z => baseGrad G (y z) i / 2
  have hnear : (fun z => fderiv ℝ (G ∘ y) z (imagDir i)) =ᶠ[𝓝 w]
      fun z => imagPart i z * b z := by
    filter_upwards [(y_smooth.continuous.tendsto w).eventually (hs.eventually (by simp))]
      with z hz using grad_imag G z i (hz.differentiableAt (by simp))
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (y w) := hs.fderiv_right (by norm_num)
  have hv : DifferentiableAt ℝ (fun x => fderiv ℝ G (y x) (Pi.single i 1)) w :=
    (hg.differentiableAt_one.comp w (y_smooth.differentiable (by simp) w)).clm_apply
      (differentiableAt_const (Pi.single i 1 : Plane))
  have db : DifferentiableAt ℝ b w := by
    unfold b baseGrad
    simp only [div_eq_mul_inv]
    exact hv.mul (differentiableAt_const _)
  have hd : ContDiffAt ℝ 2 (G ∘ y) w := hs.comp w (y_smooth.of_le (by simp)).contDiffAt
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (G ∘ y)) w := hd.fderiv_right (by norm_num)
  have he := congrArg (fun D : Z4 →L[ℝ] ℝ => D (imagDir i)) (hnear.fderiv_eq (𝕜:=ℝ))
  rw [fderiv_clm_apply hD.differentiableAt_one (differentiableAt_const _),
    ((imagPart i).hasFDerivAt.fun_mul db.hasFDerivAt).fderiv] at he
  have h0 : imagPart i w = 0 := hw
  have h1 : imagPart i (imagDir i) = 1 := by simp [imagPart,imagDir,axis]
  simp [h0,h1,b] at he
  linarith

#print axioms even_gradient
end PolarVolumes.LocalLift
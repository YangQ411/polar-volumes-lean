import Results.CanonicalFrame
import Mathlib.Analysis.Normed.Module.Alternating.Basic

noncomputable section
namespace PolarVolumes.Analytic
open Toric Moment Set
open PentagonToric (Vec)
open scoped Classical Manifold ContDiff
abbrev Form := W [⋀^Fin 3]→L[ℂ] ℂ

/-- The standard ordered coordinate volume form. -/
def standard : Form where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun u : Fin 3 → W => (Matrix.of u).det)
    simp only [Matrix.det_fin_three,Matrix.of_apply]
    fun_prop

theorem standard_apply (u : Fin 3 → W) :
    standard u = (Matrix.of fun i j => u j i).det :=
  (Matrix.det_transpose (Matrix.of u)).symm

theorem standard_basis : standard (fun j => Pi.single j (1:ℂ)) = 1 := by
  rw [standard_apply]
  have h : (Matrix.of fun i j : Fin 3 => Pi.single j (1:ℂ) i) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp [Pi.single_apply,Matrix.one_apply]
  rw [h,Matrix.det_one]

def canonical (z : W) : Form := (z 2)⁻¹ • standard
def logarithmic (z : W) : Form := (z 0 * z 1 * z 2)⁻¹ • standard

theorem canonical_apply (z : W) (u : Fin 3 → W) :
    canonical z u = (z 2)⁻¹ * (Matrix.of fun i j => u j i).det := by
  change (z 2)⁻¹ * standard u = _
  rw [standard_apply]

theorem canonical_nonzero {z : W} (hz : z ∈ cylinder) : canonical z ≠ 0 := by
  intro h
  have e : canonical z (fun j => Pi.single j (1:ℂ)) = 0 := by rw [h]; rfl
  change (z 2)⁻¹ * standard _ = 0 at e
  rw [standard_basis,mul_one] at e
  exact inv_ne_zero hz e

theorem canonical_analytic {z : W} (hz : z ∈ cylinder) :
    AnalyticAt ℂ canonical z :=
  (((show W →L[ℂ] ℂ from ContinuousLinearMap.proj 2).analyticAt z).inv hz).smul analyticAt_const

variable {ι : Type} {v : ι → Vec}
namespace Patch
variable (P : Patch v)

theorem pole_cancellation {z : W} (hz : z ∈ torus) :
    P.monomial z (height v P.hv) • logarithmic z = canonical z := by
  rw [P.height_character,logarithmic,canonical,smul_smul]
  congr 1
  field_simp [hz 0,hz 1,hz 2]

theorem canonical_frame (z : W) (hz : z ∈ cylinder) :
    canonical z (P.frame z) = P.monomial z (height v P.hv) := by
  rw [canonical_apply,P.frame_det,P.height_character,mul_comm, mul_assoc,mul_inv_cancel₀ hz,mul_one]

variable [Fintype ι]
theorem canonical_overlap (Q : Patch v) {z : W} (hz : z ∈ P.overlap Q) :
    (canonical (P.transition Q z)).compContinuousLinearMap
      (fderiv ℂ (P.transition Q) z) = canonical z := by
  ext u
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,canonical_apply,
    canonical_apply,Function.comp_def,det_columns]
  have hc : z 2 ≠ 0 := hz.1
  have hs : P.transition Q z 2 ≠ 0 := P.in_target Q hz
  have h := P.transition_jacobian Q hz
  rw [← mul_assoc,show (P.transition Q z 2)⁻¹ * (fderiv ℂ (P.transition Q) z).det =
      (z 2)⁻¹ by
      apply mul_right_cancel₀ hc
      rw [mul_assoc,h,inv_mul_cancel₀ hs,inv_mul_cancel₀ hc]]

end Patch


namespace Patch
variable (P : Patch v)

def linearAction (t : W) : W →L[ℂ] W :=
  ContinuousLinearMap.pi fun i =>
    χ t (P.weights i) • (ContinuousLinearMap.proj i : W →L[ℂ] ℂ)

theorem linearAction_apply (t z : W) : P.linearAction t z = P.diagonal t z := rfl

theorem action_det (t : W) :
    (P.linearAction t).det = χ t (P.weights 0) * χ t (P.weights 1) * χ t (P.weights 2) := by
  change LinearMap.det (P.linearAction t).toLinearMap = _
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply,linearAction,Pi.single_apply]

theorem height_weight {t : W} (ht : t ∈ torus) :
    χ t (P.weights 0) * χ t (P.weights 1) = t 2 := by
  simpa [χ,height,ev,f,localizeAt,P.hv,P.hc] using
    (P.character_factor ht (height v P.hv)).symm

theorem action_pullback {t z : W} (ht : t ∈ torus) :
    (canonical (P.diagonal t z)).compContinuousLinearMap
      (fderiv ℂ (P.diagonal t) z) = t 2 • canonical z := by
  have e : fderiv ℂ (P.diagonal t) z = P.linearAction t := (P.linearAction t).hasFDerivAt.fderiv
  ext u
  rw [e,ContinuousAlternatingMap.compContinuousLinearMap_apply,canonical_apply,Function.comp_def,
    det_columns,P.action_det,P.height_weight ht,ContinuousAlternatingMap.smul_apply,canonical_apply,
    smul_eq_mul]
  change (χ t (P.weights 2) * z 2)⁻¹ * _ = _
  rw [mul_inv]
  have hn := χ_ne ht (P.weights 2)
  field_simp

end Patch

/-- A holomorphic top form specified on the atlas via pullback on overlaps. -/
structure HolomorphicVolume (v : ι → Vec) [Fintype ι] where
  covered : Patch.Covering v
  localForm : Patch v → W → Form
  holomorphic : ∀ P z, z ∈ cylinder → AnalyticAt ℂ (localForm P) z
  nonzero : ∀ P z, z ∈ cylinder → localForm P z ≠ 0
  compatible : ∀ P Q : Patch v, ∀ z ∈ P.overlap Q,
    (localForm Q (P.transition Q z)).compContinuousLinearMap
      (fderiv ℂ (P.transition Q) z) = localForm P z

variable [Fintype ι]

def atlasVolume (h : Patch.Covering v) : HolomorphicVolume v where
  covered := h
  localForm _ := canonical
  holomorphic _ _ := canonical_analytic
  nonzero _ _ := canonical_nonzero
  compatible P Q _ := P.canonical_overlap Q

def pentagonVolume : HolomorphicVolume PentagonToric.ray := atlasVolume Patch.Pentagon.covered
def hexagonVolume : HolomorphicVolume HexagonToric.ray := atlasVolume Patch.Hexagon.covered

end PolarVolumes.Analytic

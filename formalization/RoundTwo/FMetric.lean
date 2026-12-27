import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Riemannian densities in angular and radial charts -/
noncomputable section
namespace RoundTwo.FMetric
open MeasureTheory Set
open scoped ENNReal

abbrev Point := Fin 5 → ℝ
abbrev LinkGram := Matrix (Fin 5) (Fin 5) ℝ
abbrev AA := Fin 3 ⊕ Fin 3
abbrev AGram := Matrix AA AA ℝ

/-- The standard moment-angle matrix with an additional horizontal term.
For a symplectic form the horizontal term is skew. The determinant
identity works for every horizontal matrix. -/
def omegaB (B : Matrix (Fin 3) (Fin 3) ℝ) : AGram :=
  Matrix.fromBlocks B 1 (-1) 0

def omega : AGram := omegaB 0

/-- Gram matrix in a radial coordinate and five link coordinates. -/
def radialGram (r : ℝ) (g : LinkGram) : Matrix (Unit ⊕ Fin 5) (Unit ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 1 0 0 (r^2 • g)

/-- Chart expression for the absolute Riemannian density. -/
def density {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt G.det)

theorem omega_det : omega.det = 1 := by
  let U : AGram := Matrix.fromBlocks 1 1 0 1
  let L : AGram := Matrix.fromBlocks 1 0 (-1) 1
  have hU : U.det = 1 := by simp [U, Matrix.det_fromBlocks_zero₂₁]
  have hL : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have h : U * L * U = omega := by simp [U,L,omega,omegaB,Matrix.fromBlocks_multiply]
  rw [← h, Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, one_mul]

theorem omegaB_det (B : Matrix (Fin 3) (Fin 3) ℝ) : (omegaB B).det = 1 := by
  let V : AGram := Matrix.fromBlocks 1 0 B 1
  have hV : V.det = 1 := by simp [V, Matrix.det_fromBlocks_zero₁₂]
  have h : omega * V = omegaB B := by simp [V,omega,omegaB,Matrix.fromBlocks_multiply]
  rw [← h, Matrix.det_mul, omega_det, hV, one_mul]

theorem density_compatible {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 6)
    (O G J : Matrix ι ι ℝ) (hO : O.det = 1) (hG : 0 < G.det)
    (hJ : J * J = -1) (hw : O * J = G) : density G = 1 := by
  have d : G.det = J.det := by rw [← hw, Matrix.det_mul, hO, one_mul]
  have sq : G.det * G.det = 1 := by
    rw [d, ← Matrix.det_mul, hJ, Matrix.det_neg, Matrix.det_one, hι]
    norm_num
  have one : G.det = 1 := calc
    _ = Real.sqrt (G.det * G.det) := (Real.sqrt_mul_self hG.le).symm
    _ = 1 := by rw [sq, Real.sqrt_one]
  simp [density,one]

/-- Compatibility implies unit density for every such pair of matrices. -/
def UnitCompatible {ι : Type} [Fintype ι] [DecidableEq ι] (O : Matrix ι ι ℝ) : Prop :=
  ∀ G J : Matrix ι ι ℝ, 0 < G.det → J * J = -1 → O * J = G → density G = 1

theorem unit_compatible {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = 6)
    (O : Matrix ι ι ℝ) (hO : O.det = 1) : UnitCompatible O :=
  fun G J => density_compatible hι O G J hO

theorem angularB (B : Matrix (Fin 3) (Fin 3) ℝ) : UnitCompatible (omegaB B) :=
  unit_compatible (ι := AA) (by simp [AA]) (omegaB B) (omegaB_det B)

theorem angular : UnitCompatible omega :=
  unit_compatible (ι := AA) (by simp [AA]) omega omega_det

theorem radial_density (r : ℝ) (hr : 0 ≤ r) (g : LinkGram) :
    density (radialGram r g) = ENNReal.ofReal (r^5) * density g := by
  have h : (radialGram r g).det = (r^5)^2 * g.det := by
    rw [radialGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
      Fintype.card_fin]
    ring
  unfold density
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hr _),
    ENNReal.ofReal_mul (pow_nonneg hr _)]

theorem fifth_integral :
    (∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (r^5)) = ENNReal.ofReal (1/6) := by
  have hi : IntegrableOn (fun r : ℝ => r^5) (Ioc 0 1) volume :=
    (continuous_pow 5).integrableOn_Ioc
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun r : ℝ => r^5) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using pow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num), integral_pow]
  norm_num

theorem radial (B : Set Point) (g : Point → LinkGram)
    (hg : Measurable (fun p => density (g p))) :
    (∫⁻ z in Ioc (0:ℝ) 1 ×ˢ B, density (radialGram z.1 (g z.2))) =
      ENNReal.ofReal (1/6) * ∫⁻ p in B, density (g p) := by
  have hf : Measurable (fun r : ℝ => ENNReal.ofReal (r^5)) :=
    (continuous_pow 5).measurable.ennreal_ofReal
  have eq : (∫⁻ z in Ioc (0:ℝ) 1 ×ˢ B, density (radialGram z.1 (g z.2))) =
      (∫⁻ z in Ioc (0:ℝ) 1 ×ˢ B, ENNReal.ofReal (z.1^5) * density (g z.2)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    exact radial_density _ hz.1.le _
  rw [eq, Measure.volume_eq_prod, ← Measure.prod_restrict, ← fifth_integral]
  exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable

end RoundTwo.FMetric

import Results.CanonicalVolume
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace PolarVolumes.Analytic
open Set Filter
open scoped Classical Manifold ContDiff Topology ComplexConjugate
namespace Levi

def H (f : W → ℝ) (z u v : W) := fderiv ℝ (fderiv ℝ f) z u v
def L (f : W → ℝ) (z u v : W) :=
  (H f z u v + H f z (Complex.I • u) (Complex.I • v)) / 4
/-- The conjugate-linear slot comes first. -/
def form (f : W → ℝ) (z u v : W) : ℂ := L f z u v + Complex.I * L f z (Complex.I • u) v

variable {f : W → ℝ} {T : W → W} {z : W}

theorem H_apply (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    H f z u v = fderiv ℝ (fun w => fderiv ℝ f w v) z u := by
  have h := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv]
  simp [H]

theorem H_comp (ht : AnalyticAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z)) (u v : W) :
    H (f ∘ T) z u v =
      fderiv ℝ f (T z) (fderiv ℂ (fderiv ℂ T) z u v) +
      H f (T z) (fderiv ℂ T z u) (fderiv ℂ T z v) := by
  have ht' : ContDiffAt ℂ 2 T z := ht.contDiffAt
  have hd := ht.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h₁ := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have h₂ := (ht'.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have he : (fun y => fderiv ℝ (f ∘ T) y v) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ f (T y) (fderiv ℂ T y v)) := by
    filter_upwards [ht'.eventually (by simp), ht.continuousAt.eventually (hf.eventually (by simp))]
      with y hy hfy
    rw [((hfy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((hy.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ)).fderiv]
    rfl
  rw [H_apply (hf.comp z (ht'.restrict_scalars ℝ)) u v, he.fderiv_eq]
  have hv := (h₂.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).restrictScalars ℝ
  have e := ((h₁.hasFDerivAt.comp z hd).clm_apply hv).fderiv
  simp only [Function.comp_apply] at e
  rw [e]
  simp [H]

theorem L_comp (ht : AnalyticAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z)) (u v : W) :
    L (f ∘ T) z u v = L f (T z) (fderiv ℂ T z u) (fderiv ℂ T z v) := by
  simp only [L,H_comp ht hf,map_smul,smul_apply,smul_smul,
    Complex.I_mul_I,neg_one_smul,map_neg]
  ring

theorem form_comp (ht : AnalyticAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z)) (u v : W) :
    form (f ∘ T) z u v = form f (T z) (fderiv ℂ T z u) (fderiv ℂ T z v) := by
  simp only [form,L_comp ht hf,map_smul]

theorem symmetric (hf : ContDiffAt ℝ 2 f z) (u v : W) : L f z u v = L f z v u := by
  have h := hf.isSymmSndFDerivAt (by simp)
  rw [L,L,H,H,H,H,h.eq u v,h.eq (Complex.I • u) (Complex.I • v)]

theorem skew (f : W → ℝ) (z u v : W) :
    L f z u (Complex.I • v) = - L f z (Complex.I • u) v := by
  simp only [L,H,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_apply]
  ring

theorem hermitian (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    form f z u v = conj (form f z v u) := by
  simp only [form,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [symmetric hf v u,symmetric hf (Complex.I • v) u,skew,Complex.ofReal_neg]
  ring

theorem add_right (f : W → ℝ) (z u v w : W) :
    form f z u (v+w) = form f z u v + form f z u w := by
  simp only [form,L,H,smul_add,map_add]
  push_cast
  ring

theorem real_right (f : W → ℝ) (z u v : W) (a : ℝ) :
    form f z u (a • v) = a * form f z u v := by
  simp only [form,L,H,smul_comm Complex.I a,map_smul,smul_eq_mul]
  push_cast
  ring

theorem I_right (f : W → ℝ) (z u v : W) :
    form f z u (Complex.I • v) = Complex.I * form f z u v := by
  have h : L f z (Complex.I • u) (Complex.I • v) = L f z u v := by
    rw [skew,smul_smul,Complex.I_mul_I,neg_one_smul]
    simp [L,H]
    ring
  rw [form,form,h,skew,Complex.ofReal_neg,mul_add,← mul_assoc,Complex.I_mul_I]
  ring

theorem complex_right (f : W → ℝ) (z u v : W) (a : ℂ) :
    form f z u (a • v) = a * form f z u v := by
  have h : a • v = a.re • v + a.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [add_smul,mul_smul]
    simp [Complex.coe_smul]
  rw [h,add_right,real_right,real_right,I_right]
  conv_rhs => rw [← Complex.re_add_im a]
  ring

def unit (i : Fin 3) : W := Pi.single i 1
def matrix (f : W → ℝ) (z : W) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => form f z (unit i) (unit j)

theorem decomp (u : W) : u = ∑ i, u i • unit i := by
  ext i
  simp [unit,Finset.sum_apply,Pi.single_apply]

theorem expansion (f : W → ℝ) (z u v : W) :
    form f z u v = ∑ i, v i * form f z u (unit i) := by
  let l : W →ₗ[ℂ] ℂ := {
    toFun := form f z u
    map_add' := add_right _ _ _
    map_smul' := fun a v => complex_right _ _ _ _ _ }
  change l v = _
  conv_lhs => rw [decomp v,map_sum]
  exact Finset.sum_congr rfl fun i _ => complex_right _ _ _ _ _

theorem expansion_left (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    form f z u v = ∑ i, conj (u i) * form f z (unit i) v := by
  rw [hermitian hf u v,expansion _ _ v u,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,← hermitian hf]

open scoped Matrix in
theorem matrix_comp (ht : AnalyticAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z)) :
    let J := LinearMap.toMatrix' (fderiv ℂ T z).toLinearMap
    matrix (f ∘ T) z = Jᴴ * (matrix f (T z) * J) := by
  intro J
  ext i j
  change form _ _ _ _ = _
  rw [form_comp ht hf,expansion_left hf,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [expansion, Matrix.mul_apply,Matrix.conjTranspose_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  rfl

theorem det_comp (ht : AnalyticAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z)) :
    (matrix (f ∘ T) z).det = conj (fderiv ℂ T z).det *
      ((matrix f (T z)).det * (fderiv ℂ T z).det) := by
  rw [matrix_comp ht hf,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,
    LinearMap.det_toMatrix']
  rfl

/-- Determinant divided by the squared modulus of the local canonical coefficient. -/
def density (f : W → ℝ) (z : W) : ℂ := (matrix f z).det * (z 2 * conj (z 2))

theorem form_congr {g : W → ℝ} (h : f =ᶠ[𝓝 z] g) (u v : W) :
    form f z u v = form g z u v := by
  simp only [form,L,H,(h.fderiv (𝕜:=ℝ)).fderiv_eq]

theorem matrix_congr {g : W → ℝ} (h : f =ᶠ[𝓝 z] g) :
    matrix f z = matrix g z := by
  ext i j
  exact form_congr h _ _

end Levi

namespace Patch
open Levi
open Moment
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} (P Q : Patch v)

theorem potential_transfer (φ : target v → ℝ) {z : W} (hz : z ∈ P.overlap Q) :
    (φ ∘ P.write) =ᶠ[𝓝 z] ((φ ∘ Q.write) ∘ P.transition Q) := by
  have ho : IsOpen (P.overlap Q) := (P.chart.symm.trans Q.chart).open_source
  filter_upwards [ho.eventually_mem hz] with y hy
  exact congrArg φ (Q.write_read (P.write y) hy.2).symm

theorem levi_overlap (φ : target v → ℝ) {z : W} (hz : z ∈ P.overlap Q)
    (hf : ContDiffAt ℝ 2 (φ ∘ Q.write) (P.transition Q z)) (u v : W) :
    form (φ ∘ P.write) z u v = form (φ ∘ Q.write) (P.transition Q z)
      (fderiv ℂ (P.transition Q) z u) (fderiv ℂ (P.transition Q) z v) := by
  rw [form_congr (P.potential_transfer Q φ hz),
    form_comp (P.analytic_transition Q z hz) hf]

theorem density_overlap (φ : target v → ℝ) {z : W} (hz : z ∈ P.overlap Q)
    (hf : ContDiffAt ℝ 2 (φ ∘ Q.write) (P.transition Q z)) :
    density (φ ∘ P.write) z = density (φ ∘ Q.write) (P.transition Q z) := by
  rw [density,density,matrix_congr (P.potential_transfer Q φ hz),
    det_comp (P.analytic_transition Q z hz) hf,← P.transition_jacobian Q hz,map_mul]
  ring

end Patch
end PolarVolumes.Analytic

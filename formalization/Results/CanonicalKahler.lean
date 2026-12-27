import Results.CanonicalTransfer
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace PolarVolumes.Analytic.Levi
open Set
open scoped Classical ContDiff Topology ComplexConjugate ComplexOrder

def J : W →L[ℝ] W := (Complex.I • ContinuousLinearMap.id ℂ W).restrictScalars ℝ

def dc (f : W → ℝ) (z : W) : W [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)
    ((-1/4 : ℝ) • (fderiv ℝ f z).comp J)

def omega (f : W → ℝ) : W → W [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (dc f)

variable {f : W → ℝ} {z : W}

theorem dc_apply (f : W → ℝ) (z : W) (u : Fin 1 → W) :
    dc f z u = -1/4 * fderiv ℝ f z (Complex.I • u 0) := rfl

theorem dc_cont {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n+1) f z) : ContDiffAt ℝ n (dc f) z := by
  have h : ContDiffAt ℝ n (fun y => (-1/4:ℝ) • (fderiv ℝ f y).comp J) z :=
    (contDiffAt_const (c := (-1/4:ℝ))).smul ((hf.fderiv_right (le_refl _)).clm_comp (contDiffAt_const (c:=J)))
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z h

theorem closed (hf : ContDiffAt ℝ 3 f z) : extDeriv (omega f) z = 0 :=
  extDeriv_extDeriv_apply (dc_cont (n:=2) hf) (by simp)

theorem dc_d (hf : ContDiffAt ℝ 2 f z) (u : Fin 1 → W) (v : W) :
    fderiv ℝ (fun y => dc f y u) z v = -1/4 * H f z v (Complex.I • u 0) := by
  have h := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have hd := h.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • u 0) z)
  simp only [dc_apply]
  have e := (hd.const_smul (-1/4:ℝ)).fderiv
  erw [e]
  simp [H]

theorem omega_apply (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    omega f z ![u,v] = L f z (Complex.I • u) v := by
  rw [omega,extDeriv_apply ((dc_cont (n:=1) hf).differentiableAt (by simp)),Fin.sum_univ_two]
  simp only [dc_d hf]
  change (-1:ℤ)^0 • (-1/4 * H f z u (Complex.I • v)) +
    (-1:ℤ)^1 • (-1/4 * H f z v (Complex.I • u)) = _
  have h := hf.isSymmSndFDerivAt (by simp)
  simp only [L,H,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_apply,pow_zero,pow_one,
    one_smul,h.eq v (Complex.I • u)]
  ring

theorem omega_im (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    omega f z ![u,v] = (form f z u v).im := by
  rw [omega_apply hf]
  simp [form]

theorem omega_J (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    omega f z ![u,Complex.I • v] = L f z u v := by
  rw [omega_im hf,I_right]
  simp [form]

theorem omega_positive (hf : ContDiffAt ℝ 2 f z) (hp : (matrix f z).PosDef)
    (u : W) (hu : u ≠ 0) : 0 < omega f z ![u,Complex.I • u] := by
  have he : star u ⬝ᵥ (matrix f z).mulVec u = form f z u u := by
    rw [expansion_left hf,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expansion,Matrix.mulVec,dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h := hp.dotProduct_mulVec_pos hu
  rw [he,Complex.pos_iff] at h
  rw [omega_J hf]
  simpa [form] using h.1

theorem omega_invariant (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    omega f z ![Complex.I • u,Complex.I • v] = omega f z ![u,v] := by
  rw [omega_J hf,omega_apply hf]

end PolarVolumes.Analytic.Levi

namespace PolarVolumes.Analytic.Patch
open Set Area Moment Transverse ConeHessian Levi
open PentagonToric (Vec)
open scoped Classical ContDiff Topology ComplexOrder
variable {ι : Type} [Fintype ι] {v : ι → Vec} (P Q : Patch v)

theorem omega_overlap (Φ : target v → ℝ) {z : W} (hz : z ∈ P.overlap Q)
    (hf : ContDiffAt ℝ 2 (Φ ∘ Q.write) (P.transition Q z))
    (hg : ContDiffAt ℝ 2 (Φ ∘ P.write) z) (u v : W) :
    omega (Φ ∘ P.write) z ![u,v] = omega (Φ ∘ Q.write) (P.transition Q z)
      ![fderiv ℂ (P.transition Q) z u, fderiv ℂ (P.transition Q) z v] := by
  rw [omega_im hg,omega_im hf,P.levi_overlap Q Φ hz hf]

/-- A smooth extension of the real cone potential has closed, J-invariant and
positive fundamental forms in every chart. The determinant is normalized by the
holomorphic volume form and the logarithmic Ricci coefficients vanish. -/
theorem kahler_transfer {U : Set Plane} (S : Solution U) (b : Plane) (Φ : target v → ℝ)
    (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone b S.potential (logReal w))
    (hs : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z)
    (z : W) (hz : z ∈ cylinder) :
    let F := Φ ∘ P.write
    extDeriv (omega F) z = 0 ∧
    (∀ u v, omega F z ![Complex.I • u,Complex.I • v] = omega F z ![u,v]) ∧
    (∀ u : W, u ≠ 0 → 0 < omega F z ![u,Complex.I • u]) ∧
    density F z = 1 ∧ (matrix F z).PosDef ∧ ∀ u v, ricci F z u v = 0 := by
  have h₂ (w : W) (hw : w ∈ cylinder) : ContDiffAt ℝ 2 (Φ ∘ P.write) w :=
    (hs w hw).of_le (by simp)
  have h := P.transfer S b Φ he h₂ z hz
  exact ⟨closed ((hs z hz).of_le (by simp)),omega_invariant (h₂ z hz),
    omega_positive (h₂ z hz) h.2.1,h⟩

end PolarVolumes.Analytic.Patch

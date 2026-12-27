import Results.CanonicalKahler

noncomputable section
namespace PolarVolumes.Analytic
open Set
open scoped Classical ContDiff Topology ComplexOrder
namespace Levi

/-- Real two-form in the convention i ∂ ∂̄ Φ. -/
def normalizedOmega (f : W → ℝ) : W → W [⋀^Fin 2]→L[ℝ] ℝ := (2:ℝ) • omega f

/-- Corresponding real metric, keeping the complex Levi matrix unchanged. -/
def normalizedMetric (f : W → ℝ) (z : W) : W →L[ℝ] W →L[ℝ] ℝ :=
  (1/2:ℝ) • (fderiv ℝ (fderiv ℝ f) z +
    (ContinuousLinearMap.compL ℝ W W ℝ).flip J ∘L (fderiv ℝ (fderiv ℝ f) z ∘L J))

variable {f : W → ℝ} {z : W}

theorem metric_apply (f : W → ℝ) (z u v : W) :
    normalizedMetric f z u v = 2 * L f z u v := by
  change (1/2:ℝ) * (H f z u v + H f z (Complex.I • u) (Complex.I • v)) = _
  rw [L]
  ring

theorem two_form_apply (f : W → ℝ) (z u v : W) :
    normalizedOmega f z ![u,v] = 2 * omega f z ![u,v] := rfl

theorem normalized_exact (f : W → ℝ) :
    normalizedOmega f = extDeriv ((2:ℝ) • dc f) := by
  funext z
  rw [extDeriv_smul]
  rfl

theorem normalized_closed (hf : ContDiffAt ℝ 3 f z) :
    extDeriv (normalizedOmega f) z = 0 := by
  rw [normalizedOmega,extDeriv_smul,closed hf,smul_zero]

theorem normalized_compatible (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    normalizedOmega f z ![u,Complex.I • v] = normalizedMetric f z u v := by
  rw [metric_apply,two_form_apply,omega_J hf]

theorem normalized_associated (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    normalizedOmega f z ![u,v] = normalizedMetric f z (Complex.I • u) v := by
  rw [metric_apply,two_form_apply,omega_apply hf]

theorem metric_symm (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    normalizedMetric f z u v = normalizedMetric f z v u := by
  rw [metric_apply,metric_apply,symmetric hf]

theorem metric_J (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    normalizedMetric f z (Complex.I • u) (Complex.I • v) = normalizedMetric f z u v := by
  rw [← normalized_compatible hf,← normalized_compatible hf,two_form_apply,two_form_apply,
    omega_invariant hf]

theorem normalized_positive (hf : ContDiffAt ℝ 2 f z) (hp : (matrix f z).PosDef)
    (u : W) (hu : u ≠ 0) :
    0 < normalizedMetric f z u u ∧ 0 < normalizedOmega f z ![u,Complex.I • u] := by
  rw [← normalized_compatible hf,two_form_apply]
  exact and_self_iff.mpr (mul_pos (by norm_num) (omega_positive hf hp u hu))

end Levi

namespace Patch
open Area Moment Transverse ConeHessian Levi
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} (P Q : Patch v)

theorem normalized_overlap (Φ : target v → ℝ) {z : W} (hz : z ∈ P.overlap Q)
    (hf : ContDiffAt ℝ 2 (Φ ∘ Q.write) (P.transition Q z))
    (hg : ContDiffAt ℝ 2 (Φ ∘ P.write) z) (u v : W) :
    let A := fderiv ℂ (P.transition Q) z
    normalizedOmega (Φ ∘ P.write) z ![u,v] =
      normalizedOmega (Φ ∘ Q.write) (P.transition Q z) ![A u,A v] ∧
    normalizedMetric (Φ ∘ P.write) z u v =
      normalizedMetric (Φ ∘ Q.write) (P.transition Q z) (A u) (A v) := by
  intro A
  constructor
  · rw [two_form_apply,two_form_apply,P.omega_overlap Q Φ hz hf hg]
  · rw [← normalized_compatible hg,← normalized_compatible hf,two_form_apply,two_form_apply,
      P.omega_overlap Q Φ hz hf hg,map_smul]

theorem normalized_transfer {U : Set Plane} (S : Solution U) (b : Plane) (Φ : target v → ℝ)
    (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone b S.potential (logReal w))
    (hs : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z)
    (z : W) (hz : z ∈ cylinder) :
    let F := Φ ∘ P.write
    extDeriv (normalizedOmega F) z = 0 ∧
    (∀ u v, normalizedOmega F z ![u,Complex.I • v] = normalizedMetric F z u v) ∧
    (∀ u : W, u ≠ 0 → 0 < normalizedMetric F z u u ∧
      0 < normalizedOmega F z ![u,Complex.I • u]) ∧
    density F z = 1 ∧ (matrix F z).PosDef ∧ ∀ u v, ricci F z u v = 0 := by
  have h₂ (w : W) (hw : w ∈ cylinder) : ContDiffAt ℝ 2 (Φ ∘ P.write) w :=
    (hs w hw).of_le (by simp)
  have h := P.transfer S b Φ he h₂ z hz
  exact ⟨normalized_closed ((hs z hz).of_le (by simp)),normalized_compatible (h₂ z hz),
    normalized_positive (h₂ z hz) h.2.1,h⟩

end Patch
end PolarVolumes.Analytic

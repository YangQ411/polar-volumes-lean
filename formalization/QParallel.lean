import QLevel

noncomputable section
namespace P2Q
open PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open LinkIntegral Levi Levi.Kaehler
open scoped ContDiff Matrix
set_option maxHeartbeats 450000

def ParallelJ (G : W → W →L[ℝ] W →L[ℝ] ℝ) (Γ : W → W → W → W) (z : W) : Prop :=
  (∀ u v, G z (Complex.I • u) (Complex.I • v) = G z u v) ∧
  (∀ u v w, 2 * G z (Γ z u v) w =
    fderiv ℝ (fun t => G t v w) z u + fderiv ℝ (fun t => G t u w) z v -
    fderiv ℝ (fun t => G t u v) z w) ∧
  (∀ u (V : W → W), DifferentiableAt ℝ V z →
    fderiv ℝ (Complex.I • V) z u + Γ z u (Complex.I • V z) =
      Complex.I • (fderiv ℝ V z u + Γ z u (V z)))

theorem parallelQ (P : Patch ray) (z : W) (hz : z ∈ cylinder) :
    let f := chartData.choose ∘ P.write
    ParallelJ (normalizedMetric f) (Christoffel (matrix f)) z ∧ RicciFlat f z := by
  intro f
  have h := (Intrinsic.globalGeometry chartData covered positive).2.2.2 P z hz
  have hs : ContDiffAt ℝ 2 f z := (chartData.choose_spec.2.2.2.2.2 P z hz).1.of_le (by simp)
  refine ⟨⟨metric_J hs,h.2,?_⟩,h.1⟩
  intro u V hv
  rw [fderiv_const_smul hv, smul_add]
  simp only [Christoffel, Matrix.mulVec_smul, ContinuousLinearMap.smul_apply]

theorem complexChange (P Q : Patch ray) (z : W) (hz : z ∈ P.overlap Q) (u : W) :
    fderiv ℝ (P.transition Q) z (Complex.I • u) =
      Complex.I • fderiv ℝ (P.transition Q) z u := by
  rw [(P.analytic_transition Q z hz).differentiableAt.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (P.transition Q) z) _ _

#check ParallelJ
#print axioms ParallelJ
#check parallelQ
#print axioms parallelQ
#check complexChange
#print axioms complexChange
end P2Q

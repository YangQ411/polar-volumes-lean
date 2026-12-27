import Results.FMetricDiagonal
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath

def blockTrace (A : OpenPath.Block ℝ) := A.a + A.d

/-- Diagonal comparisons and the volume ratio in the same exponential frame.
All inputs and both Hessians are evaluated at the same primal point. -/
theorem compare_chart (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) {K : Set Plane}
    {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {w : Z} (hw : ∀ i, 0 < ‖w i‖^2)
    (hf : ContDiff ℝ ∞ f) (P : Primal K f p) (hf₀ : ContDiff ℝ ∞ f₀) (P₀ : Primal K f₀ p₀)
    {B R : ℝ} (he : Gap.Trace.Estimate f f₀ B R) :
    let x := translate T (tau w)
    let H := complexHess (model T q₀ f) w
    let G := complexHess (model T q₀ f₀) w
    (1/B) * G.a ≤ H.a ∧ blockTrace H ≤ R * B * blockTrace G ∧
    determinant H = jacobian p x / jacobian p₀ x * determinant G := by
  intro x H G
  obtain ⟨h₁,h₂⟩ := diagonal_chart T q₀ hw hf P
  obtain ⟨h₃,h₄⟩ := diagonal_chart T q₀ hw hf₀ P₀
  have hl (i : Fin 2) := (he.2 x).2.1 (translate T (basis2 i))
  have hz (i : Fin 2) : 0 < radiusSq i w := hw i
  unfold blockTrace H G
  rw [h₁,h₂,h₃,h₄,mul_add,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  refine ⟨div_le_div_of_nonneg_right (hl 0).1 (hz 0).le,
    add_le_add (div_le_div_of_nonneg_right (hl 0).2 (hz 0).le)
      (div_le_div_of_nonneg_right (hl 1).2 (hz 1).le),?_⟩
  have ha : determinant H = (linearPart T).det ^ 2 * jacobian p x /
      (radiusSq 0 w * radiusSq 1 w) :=
    (chart_determinant T q₀ hw (hf.contDiffAt.of_le (by simp)) P.grad P.jac).1
  have hb : determinant G = (linearPart T).det ^ 2 * jacobian p₀ x /
      (radiusSq 0 w * radiusSq 1 w) :=
    (chart_determinant T q₀ hw (hf₀.contDiffAt.of_le (by simp)) P₀.grad P₀.jac).1
  change determinant H = _ * determinant G
  rw [ha,hb,← mul_div_assoc,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ (P₀.det_pos x).ne']
  ring

#print axioms compare_chart
end Expo
end PolarVolumes.LocalLift

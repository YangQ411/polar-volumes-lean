import Results.HolderPotential
import Results.SobolevSecondInterior

noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore Schauder
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)

theorem lift_rhs {S : Plane → Mat} {r c : ℝ} {g m : Model.L K ℝ}
    (h : LocalSolution T q₀ hs hK S r c g m)
    {f : Z → ℝ} {α M : ℝ} (hf : Bound (domain T q₀ s) α M f)
    (hg : ∀ᵐ z ∂volume.restrict (domain T q₀ s), g (liftPoint T q₀ z) = f z) :
    ∃ (G : Scalar (domain T q₀ s)) (u : ℕ → poly),
      StrongLift (domain T q₀ s) (inverseBlock S) (pull T q₀ hs hK m)
        G (fun n => (u n).val ∘ liftPoint T q₀) ∧
      (∀ᵐ z ∂volume.restrict (domain T q₀ s),
        G z + r * (pull T q₀ hs hK m) z = f z + c) ∧
      Bound (domain T q₀ s) α (M + |c|) (fun z => f z + c) := by
  obtain ⟨G,u,hG,hU⟩ := h
  refine ⟨G,u,hU,?_,?_,?_⟩
  · filter_upwards [hG,hg,pull_value T q₀ hs hK m] with z he h1 h2
    rw [h2,he,h1,Function.comp_apply,sub_add_cancel]
  · exact fun z hz => (abs_add_le _ _).trans (add_le_add_left (hf.1 z hz) _)
  · intro z hz w hw
    rw [add_sub_add_right_eq_sub]
    exact (hf.2 z hz w hw).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative control of all solution-dependent terms on the right of the
local Schauder estimate. R is the weak solution map and j is mass projection. -/
theorem data_control (j : E →L[ℝ] Model.L K ℝ)
    (R : Model.L K ℝ × ℝ →L[ℝ] E × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Model.L K ℝ) (b M : ℝ), 0 ≤ M →
      M + |(R (g,b)).2| + ‖pull T q₀ hs hK (j (R (g,b)).1)‖ ≤
        C * (M + max ‖g‖ |b|) := by
  let P := pull T q₀ hs hK
  let C := (1 + ‖P‖ * ‖j‖) * ‖R‖
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨1+C,by positivity,?_⟩
  intro g b M hM
  let x := R (g,b)
  have hx : ‖x‖ ≤ ‖R‖ * max ‖g‖ |b| := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using R.le_opNorm (g,b)
  have h1 : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def];exact le_max_left .. 
  have h2 : |x.2| ≤ ‖x‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_right ..
  have h3 : ‖P (j x.1)‖ ≤ ‖P‖ * (‖j‖ * ‖x‖) :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((j.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_nonneg _))
  have h4 : |x.2| + ‖P (j x.1)‖ ≤ C * max ‖g‖ |b| := by
    unfold C
    linarith only [h2,h3,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+‖P‖*‖j‖)]
  have hh : 0 ≤ max ‖g‖ |b| := le_trans (norm_nonneg g) (le_max_left _ _)
  change M + |x.2| + ‖P (j x.1)‖ ≤ _
  linarith [mul_nonneg hC hM]

#print axioms data_control
#print axioms lift_rhs
end PolarVolumes.LocalLift.Sobolev

import Results.GraphInverse
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set WithLp
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B]

/-- Vanishing weighted energy under an L² limit. No uniform lower bound for
the weight and no integrability of its reciprocal are required. -/
theorem weighted_limit_zero {u : ℕ → L K B} {v : L K B} {ρ : Plane → ℝ}
    (hρ : ∀ᵐ q ∂volume.restrict K, 0 < ρ q)
    (hu : Tendsto u atTop (𝓝 v))
    (hi : ∀ n, Integrable (fun q => ρ q * ‖u n q‖^2) (volume.restrict K))
    (hz : Tendsto (fun n => ∫ q in K, ρ q * ‖u n q‖^2) atTop (𝓝 0)) :
    v = 0 := by
  obtain ⟨σ,hσ,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let f : ℕ → Plane → ℝ≥0∞ := fun n q => ENNReal.ofReal (ρ q * ‖u (σ n) q‖^2)
  have hf (n : ℕ) : AEMeasurable (f n) (volume.restrict K) :=
    (hi (σ n)).aemeasurable.ennreal_ofReal
  have ht : Tendsto (fun n => ∫⁻ q in K, f n q) atTop (𝓝 0) := by
    have he : (fun n => ∫⁻ q in K, f n q) =
        fun n => ENNReal.ofReal (∫ q in K, ρ q * ‖u (σ n) q‖^2) := by
      funext n
      exact (ofReal_integral_eq_lintegral_ofReal (hi (σ n))
        (hρ.mono fun q hq => mul_nonneg hq.le (sq_nonneg _))).symm
    rw [he]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (hz.comp hσ.tendsto_atTop)
  have hfatou : (∫⁻ q in K, liminf (fun n => f n q) atTop) = 0 := by
    refine le_antisymm ?_ bot_le
    exact (lintegral_liminf_le' hf).trans_eq ht.liminf_eq
  have hz' := (lintegral_eq_zero_iff' (AEMeasurable.liminf hf)).mp hfatou
  apply Lp.ext
  filter_upwards [hρ, hlim, hz', Lp.coeFn_zero B 2 (volume.restrict K)] with q hq hq' hzero hv
  have ht' : Tendsto (fun n => f n q) atTop (𝓝 (ENNReal.ofReal (ρ q * ‖v q‖^2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul (hq'.norm.pow 2))
  have he : ENNReal.ofReal (ρ q * ‖v q‖^2) = 0 := ht'.liminf_eq.symm.trans hzero
  rw [hv]
  change v q = 0
  by_contra hn
  exact (ENNReal.ofReal_pos.mpr (mul_pos hq (pow_pos (norm_pos_iff.mpr hn) 2))).ne' he

variable [InnerProductSpace ℝ B] [CompleteSpace B]
variable (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)

/-- Strict remainder estimate for the smooth tests only. -/
def SmoothRemainder (D : tests → L K ℝ) (r : ℝ) (ρ : Plane → ℝ) : Prop :=
  ∀ u : tests, Integrable (fun q => ρ q * ‖derivL W hk hw u q‖^2) (volume.restrict K) ∧
    (∫ q in K, ρ q * ‖derivL W hk hw u q‖^2) ≤ ‖D u‖^2 - r*‖derivL W hk hw u‖^2

theorem energy_snd (x : space hk W hw) :
    energy (J hk W hw) x x = ‖x.val.snd‖^2 := by
  change ⟪x.val,x.val⟫ - ⟪x.val.fst,x.val.fst⟫ = _
  rw [WithLp.prod_inner_apply]
  change ⟪x.val.fst,x.val.fst⟫ + ⟪x.val.snd,x.val.snd⟫ - ⟪x.val.fst,x.val.fst⟫ = _
  rw [add_sub_cancel_left,real_inner_self_eq_norm_sq]

theorem derivative_limit (u : ℕ → tests) (x : space hk W hw)
    (hu : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x)) :
    Tendsto (fun n => derivL W hk hw (u n)) atTop (𝓝 x.val.snd) := by
  let dg := (WithLp.sndL 2 ℝ (L K ℝ) (L K B)).comp
    (graphSpace (A hk) (derivL W hk hw)).subtypeL
  exact (dg.continuous.tendsto x).comp hu

#print axioms weighted_limit_zero
#print axioms energy_snd
#print axioms derivative_limit
end PolarVolumes.Linearization.Model

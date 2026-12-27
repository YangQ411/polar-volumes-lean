import Results.HolderPotential
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
namespace PolarVolumes.Schauder
open Set MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [SFinite μ] [IsLocallyFiniteMeasure μ] [IsAddLeftInvariant μ]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3200000 in
theorem convolution_potential {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A M : ℝ} {f : E → ℝ} {k : ℕ → E → ℝ}
    {a : ℕ → ℝ}, 0 ≤ A → 0 ≤ M → Continuous f → LocallyIntegrable f μ →
    Bound univ α M f → Summable a →
    (∀ n, HasCompactSupport (k n)) → (∀ n, ContDiff ℝ ∞ (k n)) →
    (∀ n x, (∫ z, |k n (x-z)| ∂μ) ≤ a n ∧ (∫ z, ‖fderiv ℝ (k n) (x-z)‖ ∂μ) ≤ a n) →
    (∀ v w : E, Annuli μ (fun n x z => fderiv ℝ (fderiv ℝ (k n)) (x-z) v w)
       (A*‖v‖*‖w‖)) →
    Jet univ α ((∑' n, M * a n) + (A*(M * 2^α)) * ((1 - ((2:ℝ)^α)⁻¹)⁻¹ + C))
      (fun x => ∑' n, ∫ z, f z * k n (x-z) ∂μ) := by
  obtain ⟨C,hC,H⟩ := annular_potential (μ:=μ) hα hα'
  refine ⟨C,hC,?_⟩
  intro A M f k a hA hM hf hloc hb ha hk hd hu hann
  let L := ContinuousLinearMap.mul ℝ ℝ
  let L1 : ℝ →L[ℝ] Grad E →L[ℝ] Grad E := L.precompR E
  let u := fun n => f ⋆[L, μ] k n
  let g := fun n => f ⋆[L1, μ] fderiv ℝ (k n)
  have du (n) (x) : HasFDerivAt (u n) (g n x) x :=
    (hk n).hasFDerivAt_convolution_right L hloc ((hd n).of_le (by simp)) x
  have hs (n) : ContDiff ℝ ∞ (fderiv ℝ (k n)) := (hd n).fderiv_right (by simp)
  have dg (n : ℕ) (x : E) :=
    ((hk n).fderiv ℝ).hasFDerivAt_convolution_right L1 hloc ((hs n).of_le (by simp)) x
  apply H hA hM hf hb (ha.mul_left M) du dg
  · intro n x
    have h0 : LocallyIntegrable (fun _ : E => (1:ℝ)) μ := by
      exact continuous_const.locallyIntegrable
    constructor
    · have hi : Integrable (fun z => k n (x-z)) μ := by
        have e := (hk n).convolutionExists_right L h0 (hd n).continuous x
        change Integrable (fun z => (1:ℝ) * k n (x-z)) μ at e
        simpa using e
      change |∫ z, f z * k n (x-z) ∂μ| ≤ _
      rw [← Real.norm_eq_abs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu n x).1 hM)
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (hi.abs.const_mul M)
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hb.1 z trivial) (abs_nonneg _)
    · have aux := ((hk n).fderiv ℝ).convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Grad E →L[ℝ] Grad E) h0 (hs n).continuous x
      change Integrable (fun z => (1:ℝ) • fderiv ℝ (k n) (x-z)) μ at aux
      simp only [one_smul] at aux
      change ‖∫ z, f z • fderiv ℝ (k n) (x-z) ∂μ‖ ≤ _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu n x).2 hM)
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (aux.norm.const_mul M)
      filter_upwards with z
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb.1 z trivial) (norm_nonneg _)
  · intro v w
    refine ⟨_,hann v w,?_⟩
    intro n x
    have h2 := ((hk n).fderiv ℝ).fderiv ℝ
    have h3 := (hs n).continuous_fderiv (by simp)
    rw [convolution_precompR_apply L1 hloc h2 h3 x v]
    have ht : HasCompactSupport (fun a => fderiv ℝ (fderiv ℝ (k n)) a v) :=
      h2.isCompact.of_isClosed_subset isClosed_closure (closure_mono fun a ha => fun e => ha (by
        change fderiv ℝ (fderiv ℝ (k n)) a = 0 at e
        simp [e]))
    rw [show L1 = L.precompR E from rfl,
      convolution_precompR_apply L hloc ht (h3.clm_apply continuous_const) x w,convolution_def]
    apply integral_congr_ae
    filter_upwards with z
    exact mul_comm _ _

#print axioms convolution_potential
end PolarVolumes.Schauder

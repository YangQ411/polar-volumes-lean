import Results.HolderPotential
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace PolarVolumes.Schauder
open Filter Topology MeasureTheory Set Metric
open scoped NNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsAddHaarMeasure μ]

def scaledShell (k : X → ℝ) (j : ℕ) (x z : X) : ℝ :=
  ((2:ℝ)^j)^Module.finrank ℝ X * k (((2:ℝ)^j) • (z-x))

def shellVolume : ℝ := μ.real (closedBall 0 2)

lemma scaled_integral (k : X → ℝ) (j : ℕ) (x : X) :
    (∫ z, scaledShell k j x z ∂μ) = ∫ z, k z ∂μ := by
  unfold scaledShell
  rw [integral_const_mul]
  have h := integral_sub_right_eq_self (μ:=μ) (fun w => k (((2:ℝ)^j) • w)) x
  rw [h,Measure.integral_comp_smul_of_nonneg μ k _ (hR:=by positivity),smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]

lemma shell_domination (f : X → ℝ) (hf : Continuous f) {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ z, f z ≠ 0 → ‖z‖ ≤ 2) (hb : ∀ z, |f z| ≤ C) (j : ℕ) (x : X) :
    Integrable (scaledShell f j x) μ ∧
    (∫ z, |scaledShell f j x z| ∂μ) ≤ shellVolume μ * C := by
  let B := closedBall (0:X) 2
  let l := B.indicator (fun _ => C)
  have hm : MeasurableSet B := measurableSet_closedBall
  have hi : Integrable l μ := (integrable_indicator_iff hm).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have hi' : Integrable (scaledShell l j x) μ := by
    have h' := (integrable_comp_smul_iff μ l (show (2:ℝ)^j ≠ 0 by positivity)).mpr hi
    exact (h'.comp_sub_right x).const_mul _
  have hbound (a : X) : |f a| ≤ l a := by
    by_cases h : a ∈ B
    · rw [show l a = C from Set.indicator_of_mem h _]
      exact hb a
    · have ha : f a = 0 := by
        by_contra ne
        exact h (by simpa [B,Metric.mem_closedBall] using hs a ne)
      simp [ha,l,h]
  have hd (z : X) : |scaledShell f j x z| ≤ scaledShell l j x z := by
    unfold scaledShell
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^j)^Module.finrank ℝ X)]
    exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)
  have hct : Continuous (scaledShell f j x) := by unfold scaledShell; fun_prop
  have ht : Integrable (scaledShell f j x) μ :=
    hi'.mono' hct.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hd z)
  refine ⟨ht,(integral_mono ht.abs hi' hd).trans ?_⟩
  rw [scaled_integral]
  unfold l
  rw [integral_indicator_const _ hm,smul_eq_mul]
  exact le_rfl

#print axioms shell_domination

/-- Dilations of a compactly supported mean-zero profile satisfy all annular estimates. -/
theorem scaled_annuli (k : X → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ w, k w ≠ 0 → ‖w‖ ≤ 1) (hm : ∫ w, k w ∂μ = 0)
    (hb : ∀ w, |k w| ≤ B) (hl : ∀ a b, |k a - k b| ≤ B * dist a b) :
    Annuli μ (scaledShell k) (shellVolume μ * B) := by
  have hc : Continuous k := by
    have h : LipschitzWith ⟨B,hB⟩ k := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq]; exact hl a b
    exact h.continuous
  have hd := shell_domination μ k hc hB (fun w hw => (hk w hw).trans (by norm_num)) hb
  refine ⟨mul_nonneg measureReal_nonneg hB,fun j x => (hd j x).1,?_,
    fun j x => (scaled_integral μ k j x).trans hm,fun j x => (hd j x).2,?_⟩
  · intro j x z hn
    have hh := hk (((2:ℝ)^j) • (z-x)) (fun e => hn (by simp [scaledShell,e]))
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hh
    rw [shell,← one_div,le_div_iff₀ (by positivity),mul_comm,dist_comm,dist_eq_norm]
    exact hh
  · intro j x y hxy
    let a := ((2:ℝ)^j) • (x-y)
    have ha : ‖a‖ = 2^j * dist x y := by
      rw [dist_eq_norm]
      simp only [a,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^j)]
    let f := fun w => k w - k (w+a)
    have hs (w) (hw : f w ≠ 0) : ‖w‖ ≤ 2 := by
      by_cases e : k w = 0
      · have t : k (w+a) ≠ 0 := by intro hh; exact hw (by simp [f,e,hh])
        have hn := norm_sub_le (w+a) a
        rw [add_sub_cancel_right] at hn
        linarith [hk _ t]
      exact (hk w e).trans (by norm_num)
    have hbf (w) : |f w| ≤ B * (2^j * dist x y) := by
      rw [← ha]
      simpa [f,dist_eq_norm] using hl w (w+a)
    have hd' := shell_domination μ f (hc.sub (hc.comp (continuous_id.add continuous_const)))
      (by positivity : 0 ≤ B * (2^j * dist x y)) hs hbf j x
    have he (w : X) : scaledShell k j x w - scaledShell k j y w = scaledShell f j x w := by
      unfold scaledShell f a
      rw [← mul_sub, ← smul_add]
      rw [show w - x + (x - y) = w - y by abel]
    simp_rw [he]
    rw [mul_assoc]
    exact hd'.2

#print axioms scaled_annuli
end PolarVolumes.Schauder

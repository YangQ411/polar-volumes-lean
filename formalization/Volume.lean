import RoundTwo.FAngular
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set RoundTwo RoundTwo.FG RoundTwo.FMetric
noncomputable section
namespace P2Vol
set_option maxHeartbeats 1200000
open scoped ENNReal

/-- One chart only. No moment image, global section or orbit classification. -/
theorem local_mass {T : Type} [MeasurableSpace T] {μ : Measure T}
    {U : Set FA.Coord} {f : FA.Coord → T} {G : FA.Coord → AGram}
    (c : MetricChart μ U f G)
    (O J : FA.Coord → AGram)
    (ho : ∀ p ∈ U, Hamilton (O p))
    (hg : ∀ p ∈ U, Compatible (O p) (G p) (J p))
    (A : Set FA.Coord) (hm : MeasurableSet A) (hs : A ⊆ U) :
    μ (f '' A) = volume A := by
  rw [c.riemannian A hm hs]
  calc
    _ = ∫⁻ _p in A, (1 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with p hp
      have hu : UnitCompatible (O p) := by
        rw [blocks (ho p (hs hp))]
        exact angularB _
      exact density_one hu (hg p (hs hp))
    _ = volume A := by simp

def gap (t : ℝ) := 1 / t ^ 3 - (4 - 3 * t)
theorem factor {t : ℝ} (h : 0 < t) :
    gap t = (t-1)^2 * (3*t^2+2*t+1) / t^3 := by
  unfold gap
  field_simp
  ring

/-- Strict global comparison after the mean identity. -/
theorem strictTrial {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] (a : X → ℝ) (hc : Continuous a) (hp : ∀ x, 0 < a x)
    (mean : ∫ x, a x ∂μ = μ.real univ) (hne : ∃ x, a x ≠ 1) :
    μ.real univ < ∫ x, 1 / (a x)^3 ∂μ := by
  have ha : Continuous (fun x => 1 / (a x)^3) :=
    continuous_const.div (hc.pow 3) (fun x => pow_ne_zero 3 (hp x).ne')
  have hb : Continuous (fun x => 4 - 3 * a x) := by fun_prop
  have hgap : Continuous (fun x => gap (a x)) := ha.sub hb
  obtain ⟨x,hx⟩ := hne
  have hx' : 0 < gap (a x) := by
    rw [factor (hp x)]
    have h : 0 < (a x - 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    have := hp x
    positivity
  have pos := integral_pos_of_integrable_nonneg_ne_zero (μ := μ) hgap
    (hgap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      intro y
      change 0 ≤ gap (a y)
      rw [factor (hp y)]
      have := hp y
      positivity) hx'.ne'
  unfold gap at pos
  have ia := ha.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ib := hb.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ic := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [integral_sub ia ib, integral_sub (integrable_const (4 : ℝ)) (ic.const_mul 3),
    integral_const_mul, mean, integral_const, smul_eq_mul] at pos
  linarith

#check local_mass
#print axioms local_mass
#check gap
#print axioms gap
#check factor
#print axioms factor
#check strictTrial
#print axioms strictTrial
end P2Vol

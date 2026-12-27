import Results.HolderSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace PolarVolumes.Schauder
open Filter Topology MeasureTheory Set

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

def shell (j : ℕ) := ((2:ℝ)^j)⁻¹

/-- Integral size, cancellation and translation variation on a dyadic annulus. -/
structure Annuli (μ : Measure X) (K : ℕ → X → X → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  integrable : ∀ j x, Integrable (K j x) μ
  support : ∀ j x z, K j x z ≠ 0 → dist x z ≤ shell j
  mean : ∀ j x, ∫ z, K j x z ∂μ = 0
  size : ∀ j x, (∫ z, |K j x z| ∂μ) ≤ A
  shift : ∀ j x y, 2^j * dist x y ≤ 1 →
    (∫ z, |K j x z - K j y z| ∂μ) ≤ A * (2^j * dist x y)

variable {α M : ℝ} {f : X → ℝ}

lemma pairing {k : X → ℝ} (hk : Integrable k μ) (hf : Continuous f)
    (h : Bound univ α M f) : Integrable (fun z => k z * f z) μ := by
  apply (hk.abs.mul_const M).mono' (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.1 z trivial) (abs_nonneg _)

theorem cancelled_bound (hα : 0 < α) (hM : 0 ≤ M) (hf : Continuous f)
    (h : Bound univ α M f) {k : X → ℝ} (hk : Integrable k μ)
    (hm : ∫ z, k z ∂μ = 0) (x : X) (j : ℕ)
    (hs : ∀ z, k z ≠ 0 → dist x z ≤ 2 * shell j) :
    |∫ z, k z * f z ∂μ| ≤ (∫ z, |k z| ∂μ) * (M * 2^α * ((2^α)⁻¹)^j) := by
  have ht := pairing hk hf h
  have hq : (2*shell j)^α = 2^α * ((2^α)⁻¹)^j := by
    have hz : 0 ≤ shell j := by unfold shell; positivity
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hz,shell,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), inv_pow]
  have hs' : (∫ z, k z * f z - k z * f x ∂μ) = ∫ z, k z * f z ∂μ := by
    rw [integral_sub ht (hk.mul_const _),integral_mul_const,hm,zero_mul,sub_zero]
  rw [← hs',← Real.norm_eq_abs,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hk.abs.mul_const _)
  filter_upwards with z
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  by_cases ez : k z = 0
  · simp [ez]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_assoc,← hq]
  refine (h.2 z trivial x trivial).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [dist_comm]
  exact Real.rpow_le_rpow dist_nonneg (hs z ez) hα.le

theorem series_estimate (hα : 0 < α) (hα' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℕ → X → X → ℝ} {A M : ℝ} {f : X → ℝ},
    Annuli μ K A → 0 ≤ M → Continuous f → Bound univ α M f →
    let u := fun j x => ∫ z, K j x z * f z ∂μ
    (∀ x, Summable fun n => u n x) ∧
    Bound univ α (C * (A * (M * 2^α))) (fun x => ∑' j, u j x) := by
  obtain ⟨C,hC,h⟩ := sum_holder (X:=X) hα hα'
  refine ⟨C,hC,?_⟩
  intro K A M f k hM hf hb u
  have ha := k.nonneg
  have hs (j : ℕ) (x : X) (_ : x ∈ univ) :
      |u j x| ≤ A * (M * 2^α) * ((2^α)⁻¹)^j := by
    have he (z) (hz : K j x z ≠ 0) := k.support j x z hz
    refine (cancelled_bound hα hM hf hb (k.integrable j x) (k.mean j x) x j
      (fun z hz => by linarith [he z hz,dist_nonneg (x:=x) (y:=z)])).trans ?_
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_right (k.size j x) (by positivity)
  have hd (j : ℕ) (x : X) (_ : x ∈ univ) (y : X) (_ : y ∈ univ)
      (hd : 2^j * dist x y ≤ 1) :
      |u j x - u j y| ≤ A * (M * 2^α) * ((2^α)⁻¹)^j * (2^j * dist x y) := by
    have hd' : dist x y ≤ shell j := by
      unfold shell
      rw [← one_div, le_div_iff₀ (by positivity),mul_comm]
      exact hd
    let l := fun z => K j x z - K j y z
    have hm : ∫ z, l z ∂μ = 0 := by
      unfold l
      rw [integral_sub (k.integrable j x) (k.integrable j y),k.mean,k.mean,sub_zero]
    have hz (z) (nz : l z ≠ 0) : dist x z ≤ 2 * shell j := by
      by_cases h' : K j x z = 0
      · have yy : K j y z ≠ 0 := by intro eq; exact nz (by simp [l,h',eq])
        linarith [dist_triangle x y z,k.support j y z yy]
      linarith [k.support j x z h',dist_nonneg (x:=x) (y:=z)]
    dsimp only [u]
    rw [← integral_sub (pairing (k.integrable j x) hf hb) (pairing (k.integrable j y) hf hb)]
    simp_rw [← sub_mul]
    refine (cancelled_bound hα hM hf hb ((k.integrable j x).sub (k.integrable j y)) hm x j hz).trans ?_
    refine (mul_le_mul_of_nonneg_right (k.shift j x y hd) (by positivity : 0 ≤ M * 2^α * ((2^α)⁻¹)^j)).trans ?_
    exact le_of_eq (by ring)
  obtain ⟨h1,h2⟩ := h univ (A * (M * 2^α)) (by positivity) u hs hd
  exact ⟨fun x => h1 x trivial,h2⟩

#print axioms series_estimate
end PolarVolumes.Schauder

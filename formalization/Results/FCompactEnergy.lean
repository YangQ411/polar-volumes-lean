import Results.FCompactRescale
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

open Metric

/-- All estimates are uniform over the bounded coefficient set. The inverse
identity excludes degeneration even on its closure. -/
theorem energy_estimates (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ G H P : Sq ℂ, ∀ Q X : Fam ℂ,
      G.PosDef → H.PosDef → G * H = 1 →
      (∀ i j, ‖G i j‖ ≤ B) → (∀ i j, ‖H i j‖ ≤ B) →
      (∀ i j, ‖P i j‖ ≤ B) → (∀ i j k, ‖Q i j k‖ ≤ B) →
      0 ≤ (energy G H X).re ∧ (∀ i j k, ‖X i j k‖^2 ≤ C * (energy G H X).re) ∧
      (energy G H X).re ≤ C * (traceGain G H X).re ∧
      |(lower G H P Q X).re| ≤ C * (1 + (energy G H X).re) := by
  obtain ⟨A,hA,ha⟩ := rescale_estimates B
  obtain ⟨D,hD,hd⟩ := rescale_lower B
  let C := max A (D * max 1 A)
  have hC : A ≤ C := le_max_left _ _
  refine ⟨C,hA.trans_le hC,?_⟩
  intro G H P Q X hg hh he g h p q
  have hB : 0 ≤ B := (norm_nonneg _).trans (g 0 0)
  have hgh : (G,H) ∈ inverseRange B := by
    refine ⟨⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩,
      hg.posSemidef,hh.posSemidef,he⟩
    · rw [dist_zero_right]; exact (Matrix.norm_le_iff hB).mpr g
    rw [dist_zero_right]; exact (Matrix.norm_le_iff hB).mpr h
  have hq : ‖Q‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun i =>
    (Matrix.norm_le_iff hB).mpr (q i)
  have h₀ := energy_nonneg hg hh X
  obtain ⟨hx,hg'⟩ := ha G H hgh X
  have ht : 0 ≤ (traceGain G H X).re := nonneg_of_mul_nonneg_right (h₀.trans hg') hA
  refine ⟨h₀,?_,hg'.trans (mul_le_mul_of_nonneg_right hC ht),?_⟩
  · intro i j k
    have hu : ‖X i j k‖ ≤ ‖X‖ := (Matrix.norm_le_iff (norm_nonneg X)).mp
      (norm_le_pi_norm X i) j k
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
      (hx.trans (mul_le_mul_of_nonneg_right hC h₀))
  apply (hd G H P Q X hgh ((Matrix.norm_le_iff hB).mpr p) hq).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A (D * max 1 A)) (by positivity))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  rw [mul_add,mul_one]
  exact add_le_add (le_max_left _ _) (hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀))

#print axioms energy_estimates
end PolarVolumes.LocalLift.Calabi
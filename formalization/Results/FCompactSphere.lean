import Results.FCompactContinuity
import Results.FCompactPositive
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

open Metric

theorem sphere_estimates (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G H : Sq ℂ), (G,H) ∈ inverseRange B →
      ∀ X : Fam ℂ, ‖X‖ = 1 →
        1 ≤ C * (energy G H X).re ∧ (energy G H X).re ≤ C * (traceGain G H X).re := by
  let S := inverseRange B ×ˢ sphere (0:Fam ℂ) 1
  have hk : IsCompact S := (inverse_compact B).prod (isCompact_sphere _ _)
  let e := fun z : (Sq ℂ × Sq ℂ) × Fam ℂ => (energy z.1.1 z.1.2 z.2).re
  let d := fun z : (Sq ℂ × Sq ℂ) × Fam ℂ => (traceGain z.1.1 z.1.2 z.2).re
  have he : Continuous e := by unfold e energy; fun_prop
  have hd : Continuous d := by unfold d; fun_prop
  have hp (z) (hz : z ∈ S) : 0 < e z ∧ 0 < d z := by
    obtain ⟨hg,hh⟩ := inverse_pos hz.1
    have hx : z.2 ≠ 0 := by
      intro h
      have hn := mem_sphere.mp hz.2
      simp [h] at hn
    exact ⟨energy_pos hg hh hx,gain_pos hg hh hx⟩
  obtain ⟨A,hA⟩ := hk.bddAbove_image
    ((continuousOn_const (c:=(1:ℝ))).div he.continuousOn (fun z hz => (hp z hz).1.ne'))
  obtain ⟨D,hD⟩ := hk.bddAbove_image
    (he.continuousOn.div hd.continuousOn (fun z hz => (hp z hz).2.ne'))
  refine ⟨max 1 (max A D),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro G H h X hx
  let z := ((G,H),X)
  have hz : z ∈ S := ⟨h,mem_sphere.mpr (by simpa [z] using hx)⟩
  exact ⟨(div_le_iff₀ (hp z hz).1).mp ((hA (mem_image_of_mem _ hz)).trans
      ((le_max_left A D).trans (le_max_right _ _))),
    (div_le_iff₀ (hp z hz).2).mp ((hD (mem_image_of_mem _ hz)).trans
      ((le_max_right A D).trans (le_max_right _ _)))⟩

theorem ball_lower (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ G H P : Sq ℂ, ∀ Q X : Fam ℂ,
      (G,H) ∈ inverseRange B → ‖P‖ ≤ B → ‖Q‖ ≤ B → ‖X‖ ≤ 1 →
      |(lower G H P Q X).re| ≤ C := by
  let S := inverseRange B ×ˢ closedBall (0:Sq ℂ) B ×ˢ
    closedBall (0:Fam ℂ) B ×ˢ closedBall (0:Fam ℂ) 1
  have hk : IsCompact S := (inverse_compact B).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  let f := fun z : (Sq ℂ × Sq ℂ) × Sq ℂ × Fam ℂ × Fam ℂ =>
    (lower z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2).re
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro G H P Q X h hP hQ hX
  rw [← Real.norm_eq_abs]
  apply le_trans _ (le_max_right _ _)
  refine hC ((G,H),P,Q,X) ⟨h,?_,?_,?_⟩
  · simpa using hP
  · simpa using hQ
  · simpa using hX

#print axioms sphere_estimates
#print axioms ball_lower
end PolarVolumes.LocalLift.Calabi
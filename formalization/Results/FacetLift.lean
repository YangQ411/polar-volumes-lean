import Results.LiftElliptic

noncomputable section
namespace PolarVolumes.LocalLift
open Area Matrix Filter Topology Set
open scoped MatrixOrder

private theorem compare_at_positive {a b : ℝ} {z : Fin 2 → ℂ}
    {T S : Matrix (Fin 2) (Fin 2) ℝ} (hab : a ≤ b) (hp : ∀ i, 0 < y z i)
    (h : a • ((diagonal (y z))⁻¹ + T) ≤ b • ((diagonal (y z))⁻¹ + S)) :
    a • block (L z) T ≤ b • block (L z) S := by
  have hd : (diagonal (y z)).det ≠ 0 := by
    rw [det_diagonal]
    exact (Finset.prod_pos fun i _ => hp i).ne'
  let P := 1 - (L z)ᵀ * (diagonal (y z))⁻¹ * L z
  have hp' : P.PosSemidef := block_projection _ (L_mul_transpose z) hd
  have e (A : Matrix (Fin 2) (Fin 2) ℝ) :
      block (L z) A = P + (L z)ᵀ * ((diagonal (y z))⁻¹ + A) * L z := by
    rw [Matrix.mul_add, Matrix.add_mul, ← add_assoc]
    unfold P
    rw [sub_add_cancel, block]
  have hc := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (L z)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] at hc
  have hv := (hp'.smul (sub_nonneg.mpr hab)).add hc
  rw [sub_smul] at hv
  rw [Matrix.le_iff, e, e, smul_add, smul_add, add_sub_add_comm]
  exact hv

set_option maxHeartbeats 1000000 in
/-- A common two-sided Hessian comparison in label coordinates lifts with
the same constants to both complex planes, including the coordinate axes. -/
theorem facet_comparison {U : Set Plane}
    {S₀ S : Plane → Matrix (Fin 2) (Fin 2) ℝ} {c C : ℝ}
    (hu : IsOpen U) (hs₀ : ContinuousOn S₀ (U ∩ quadrant))
    (hs : ContinuousOn S (U ∩ quadrant)) (hc : c ≤ 1) (hC : 1 ≤ C)
    (h : ∀ q ∈ U, (∀ i, 0 < q i) →
      c • ((diagonal q)⁻¹ + S₀ q) ≤ (diagonal q)⁻¹ + S q ∧
      (diagonal q)⁻¹ + S q ≤ C • ((diagonal q)⁻¹ + S₀ q))
    (z : Fin 2 → ℂ) (hz : y z ∈ U) :
    c • block (L z) (S₀ (y z)) ≤ block (L z) (S (y z)) ∧
    block (L z) (S (y z)) ≤ C • block (L z) (S₀ (y z)) := by
  obtain ⟨w,hw,hw'⟩ := approach_axes z
  have hy := (y_smooth.continuous.tendsto z).comp hw
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), y (w t) ∈ U := hy.eventually (hu.eventually_mem hz)
  have he : Tendsto (fun t => y (w t)) (𝓝[>] (0 : ℝ)) (𝓝[U ∩ quadrant] (y z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, hn.mono fun t ht => ⟨ht,y_quadrant _⟩⟩
  have ht (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (ha : ContinuousOn A (U ∩ quadrant)) :
      Tendsto (fun t => block (L (w t)) (A (y (w t)))) (𝓝[>] (0 : ℝ))
        (𝓝 (block (L z) (A (y z)))) := by
    have hc' : Continuous (fun p : (Fin 2 → ℂ) × Matrix (Fin 2) (Fin 2) ℝ =>
        block (L p.1) p.2) := by
      have hl := L_continuous.comp (continuous_fst (Y := Matrix (Fin 2) (Fin 2) ℝ))
      exact continuous_const.add ((hl.matrix_transpose.matrix_mul continuous_snd).matrix_mul hl)
    have ht' := (hc'.tendsto (z,A (y z))).comp
      (hw.prodMk_nhds ((ha (y z) ⟨hz,y_quadrant _⟩).tendsto.comp he))
    exact ht'
  constructor
  · apply le_of_tendsto_of_tendsto (tendsto_const_nhds.smul (ht S₀ hs₀)) (ht S hs)
    filter_upwards [hn, self_mem_nhdsWithin] with t ht' ht0
    have hh := (h _ ht' (hw' t ht0)).1
    simpa only [one_smul] using compare_at_positive (T := S₀ (y (w t))) (S := S (y (w t)))
      hc (hw' t ht0) (by simpa only [one_smul] using hh)
  · apply le_of_tendsto_of_tendsto (ht S hs) (tendsto_const_nhds.smul (ht S₀ hs₀))
    filter_upwards [hn, self_mem_nhdsWithin] with t ht' ht0
    have hh := (h _ ht' (hw' t ht0)).2
    simpa only [one_smul] using compare_at_positive (T := S (y (w t))) (S := S₀ (y (w t)))
      hC (hw' t ht0) (by simpa only [one_smul] using hh)

#print axioms facet_comparison
end PolarVolumes.LocalLift

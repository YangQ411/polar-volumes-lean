import Results.LiftBounds
import Results.LiftDifferential

noncomputable section
namespace PolarVolumes.LocalLift
open Area Matrix Filter Topology Set

theorem L_continuous : Continuous L := by
  apply continuous_matrix
  intro i j
  simp only [L, Matrix.of_apply, realVec]
  split_ifs <;> fun_prop

theorem y_quadrant (z : Fin 2 → ℂ) : y z ∈ quadrant := by
  intro i
  exact div_nonneg (sq_nonneg _) (by norm_num)

/-- Approach both polar axes without moving the coordinates that are already nonzero. -/
theorem approach_axes (z : Fin 2 → ℂ) :
    ∃ w : ℝ → Fin 2 → ℂ, Tendsto w (𝓝[>] 0) (𝓝 z) ∧
      ∀ t > 0, ∀ i, 0 < y (w t) i := by
  let w := fun t : ℝ => fun i => if z i = 0 then (t : ℂ) else z i
  have hc : Continuous w := by
    apply continuous_pi
    intro i
    unfold w
    split_ifs <;> fun_prop
  have h0 : w 0 = z := by
    ext i
    by_cases h : z i = 0 <;> simp [w,h]
  refine ⟨w, h0 ▸ (hc.continuousWithinAt (x := 0) (s := Ioi 0)), ?_⟩
  intro t ht i
  have hv : w t i ≠ 0 := by
    unfold w
    split_ifs with h
    · simpa using ht.ne'
    · exact h
  exact div_pos (pow_pos (norm_pos_iff.mpr hv) 2) (by norm_num)

variable {U : Set Plane} {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}

set_option maxHeartbeats 800000 in
/-- At each point on the lifted patch the real coefficient and its inverse
are positive definite, including points with one or both coordinates zero.
The original singular Hessian is used only at strictly positive labels. -/
theorem axes_positive (hu : IsOpen U) (hs : ContinuousOn S (U ∩ quadrant))
    (hp : ∀ q ∈ U, (∀ i, 0 < q i) → ((diagonal q)⁻¹ + S q).PosDef)
    (z : Fin 2 → ℂ) (hz : y z ∈ U) (hd : (1 + diagonal (y z) * S (y z)).det ≠ 0) :
    (block (L z) (S (y z))).PosDef ∧ (block (L z) (S (y z)))⁻¹.PosDef := by
  obtain ⟨w,hw,hw'⟩ := approach_axes z
  have hy := (y_smooth.continuous.tendsto z).comp hw
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), y (w t) ∈ U := hy.eventually (hu.eventually_mem hz)
  have he : Tendsto (fun t => y (w t)) (𝓝[>] (0 : ℝ)) (𝓝[U ∩ quadrant] (y z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy, hn.mono fun t ht => ⟨ht,y_quadrant _⟩⟩
  refine block_posDef_limit (L z) (S (y z)) (A := fun t => L (w t))
    (T := fun t => S (y (w t))) (d := fun t => diagonal (y (w t)))
    ((L_continuous.tendsto z).comp hw)
    ((hs (y z) ⟨hz,y_quadrant _⟩).tendsto.comp he) (L_mul_transpose z) hd ?_
  filter_upwards [hn, self_mem_nhdsWithin] with t ht ht'
  have ha := hw' t ht'
  refine ⟨L_mul_transpose _, ?_, hp _ ht ha⟩
  rw [det_diagonal]
  exact (Finset.prod_pos fun i _ => ha i).ne'

/-- Compact lifted patches have simultaneous Euclidean bounds for B and B⁻¹.
They may depend on the patch and the smooth correction. -/
theorem axes_elliptic {K : Set (Fin 2 → ℂ)} (hk : IsCompact K)
    (hu : IsOpen U) (hs : ContinuousOn S (U ∩ quadrant))
    (hp : ∀ q ∈ U, (∀ i, 0 < q i) → ((diagonal q)⁻¹ + S q).PosDef)
    (hy : MapsTo y K U) (hd : ∀ z ∈ K, (1 + diagonal (y z) * S (y z)).det ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z ∈ K, ∀ v : Fin 2 × Fin 2 → ℝ,
      (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (block (L z) (S (y z)) *ᵥ v) ∧
        v ⬝ᵥ (block (L z) (S (y z)) *ᵥ v) ≤ b * (v ⬝ᵥ v)) ∧
      (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((block (L z) (S (y z)))⁻¹ *ᵥ v) ∧
        v ⬝ᵥ ((block (L z) (S (y z)))⁻¹ *ᵥ v) ≤ b * (v ⬝ᵥ v)) := by
  have hc : ContinuousOn (S ∘ y) K :=
    hs.comp y_smooth.continuous.continuousOn (fun z hz => ⟨hy hz,y_quadrant z⟩)
  exact block_elliptic hk L_continuous.continuousOn hc fun z hz =>
    (axes_positive hu hs hp z (hy hz) (hd z hz)).1

#print axioms L_continuous
#print axioms y_quadrant
#print axioms approach_axes
#print axioms axes_positive
#print axioms axes_elliptic

end PolarVolumes.LocalLift

import Results.WeightedCut

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set
open scoped ContDiff
variable {V : VF} {φ φ₀ w k : Plane → ℝ}

def Bounded (V : VF) : Prop :=
  ∃ M : ℝ, ∀ i x, ‖V i x‖ ≤ M ∧ ∀ j, ‖D j (V i) x‖ ≤ M

lemma flux_integrable (hw : ContDiff ℝ ∞ w) (hv : Smooth V) (hi : Integrable (density w))
    (hb : Bounded V) (i : I) : Integrable (flux w V i) := by
  obtain ⟨M,hM⟩ := hb
  refine (hi.mul_const (M*M + M*M)).mono'
    ((flux_smooth hw hv i).continuous.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [flux,norm_mul,Real.norm_of_nonneg (density_pos w x).le]
  apply mul_le_mul_of_nonneg_left _ (density_pos w x).le
  apply (norm_add_le _ _).trans
  have h (j : I) : ‖D j (V i) x * V j x‖ ≤ M*M := by
    rw [norm_mul]
    exact mul_le_mul ((hM i x).2 j) (hM j x).1 (norm_nonneg _) (le_trans (norm_nonneg _) (hM i x).1)
  exact add_le_add (h 0) (h 1)

theorem integrated_bochner (hw : ContDiff ℝ ∞ w) (hv : Smooth V)
    (hi : ∀ i, Integrable (total w V i))
    (ha : Integrable (fun x => density w x * (squareTrace V x + 3 * Q w x (val V x))))
    (hb : Integrable (fun x => density w x * (weighted w V x)^2)) :
    (∫ x, density w x * (weighted w V x)^2) =
    ∫ x, density w x * (squareTrace V x + 3 * Q w x (val V x)) := by
  have he : div (total w V) = fun x => density w x * (squareTrace V x + 3 * Q w x (val V x))
      - density w x * (weighted w V x)^2 := by
    funext x
    rw [bochner_div hw hv,mul_sub]
  have hd : Integrable (div (total w V)) := he.symm ▸ ha.sub hb
  have h := integrated_div (total_smooth hw hv) hi hd
  rw [he,integral_sub ha hb] at h
  exact (sub_eq_zero.mp h).symm

/-- Strict exclusion for the weighted divergence operator under the hypotheses
of path II. Integrability of the density and boundedness of V and its first
derivatives suffice, without any control on second derivatives at infinity. -/
theorem no_eigen (hφ : ContDiff ℝ ∞ φ) (pφ : Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (p₀ : Positive φ₀) (hk : ContDiff ℝ ∞ k)
    (hv : Smooth V) (he : ∀ i, D i k = action φ V i) (hb : Bounded V)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (c : ℝ) (hi : Integrable (density (mix φ φ₀ t c)))
    (hl : weighted (mix φ φ₀ t c) V = fun x => (-3*t) * k x) : k = 0 := by
  have hw := mix_smooth hφ h₀ t c
  let F := flux (mix φ φ₀ t c) V
  have ht' : 0 < 3*(1-t) := mul_pos (by norm_num) (sub_pos.mpr ht.2)
  have pos (x : Plane) (hx : val V x ≠ 0) : 0 < div F x := by
    rw [eigen_div hφ h₀ hk hv he t c hl]
    exact mul_pos (density_pos _ _) (add_pos_of_nonneg_of_pos
      (trace_nonneg hφ pφ hk hv he x) (mul_pos ht' (p₀ x _ hx)))
  have nn (x : Plane) : 0 ≤ div F x := by
    by_cases hx : val V x = 0
    · rw [eigen_div hφ h₀ hk hv he t c hl,hx]
      apply mul_nonneg (density_pos _ _).le
      simpa [Q] using trace_nonneg hφ pφ hk hv he x
    exact (pos x hx).le
  have nz := no_source (flux_smooth hw hv) (flux_integrable hw hv hi hb) nn
  have hV (x) : val V x = 0 := by
    by_contra hn
    exact (pos x hn).ne' (nz x)
  have ev : V = 0 := funext fun i => funext fun x => congrFun (hV x) i
  rw [ev] at hl
  funext x
  have hx := (congrFun hl x).symm
  have h : (-3*t) * k x = 0 := by simpa [weighted,div,D] using hx
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ht.1.ne')

end PolarVolumes.Gap
end
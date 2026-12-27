import Results.OperatorGraphMeasure

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse Gap
open scoped Topology ContDiff RealInnerProductSpace
variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B] {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
variable (P : Sublevel.AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
  (h₀ : ContDiff ℝ ∞ φ₀)
variable (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)
    (hq : ∀ x α, ‖W (p x) α‖^2 = Q φ x (fun i => α (e i)))

include hφ hq in
theorem pairing_factor (x : Plane) (α β : Plane →L[ℝ] ℝ) :
    ⟪W (p x) α, W (p x) β⟫ =
    α (e 0) * (β (e 0) * Hess φ x 0 0 + β (e 1) * Hess φ x 1 0) +
    α (e 1) * (β (e 0) * Hess φ x 0 1 + β (e 1) * Hess φ x 1 1) := by
  have hh := hq x (α + β)
  rw [map_add,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    real_inner_comm (W (p x) α) (W (p x) β),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hq,hq] at hh
  have hs : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  simp only [Q,Fin.sum_univ_two,add_apply,hs] at hh
  rw [hs]
  linarith only [hh]

include P hφ hq in
theorem test_pairing (u v : tests) (x : Plane) :
    ⟪differential W u (p x), differential W v (p x)⟫ =
      lift u.val p 0 x * D 0 (v.val ∘ p) x + lift u.val p 1 x * D 1 (v.val ∘ p) x := by
  change ⟪W (p x) (fderiv ℝ u.val (p x)), W (p x) (fderiv ℝ v.val (p x))⟫ = _
  rw [pairing_factor hφ W hq,chain_rule P hφ x ((tests_smooth v).differentiable (by simp) _),
    chain_rule P hφ x ((tests_smooth v).differentiable (by simp) _)]
  rfl

include P hφ hw hq in
theorem test_lift_bounded (u : tests) : Gap.Bounded (lift u.val p) := by
  let α (j : I) := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) j
  let F (y : Plane) (i j : I) := inner ℝ (W y (α j)) (W y (fderiv ℝ (D i u.val) y))
  have hF : Continuous F := continuous_pi fun i => continuous_pi fun j =>
    (hw.clm_apply continuous_const).inner
      (hw.clm_apply ((D_inf (tests_smooth u) i).continuous_fderiv (by simp)))
  have hd (i j : I) (x : Plane) : D j (lift u.val p i) x = F (p x) i j := by
    change D j (D i u.val ∘ p) x = _
    rw [chain_rule P hφ x ((D_inf (tests_smooth u) i).differentiable (by simp) _)]
    unfold F
    rw [pairing_factor hφ W hq]
    fin_cases j <;> simp [α,e,D]
  obtain ⟨C,hC⟩ := P.compact.exists_bound_of_continuousOn hF.continuousOn
  have hc : Continuous (fun y i => D i u.val y) :=
    continuous_pi fun i => (D_inf (tests_smooth u) i).continuous
  obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M C,fun i x => ?_⟩
  have hx : p x ∈ K := interior_subset (P.image ▸ mem_range_self x)
  constructor
  · exact (norm_le_pi_norm (fun l => D l u.val (p x)) i).trans ((hM _ hx).trans (le_max_left _ _))
  · intro j
    rw [hd]
    exact (norm_le_pi_norm (F (p x) i) j).trans ((norm_le_pi_norm (F (p x)) i).trans
      ((hC _ hx).trans (le_max_right _ _)))

include P hφ hp h₀ in
theorem weighted_trace (u : tests) (x : Plane) :
    weighted (mix φ φ₀ t 0) (lift u.val p) x = ((hm φ x)⁻¹ * hm (u.val ∘ p) x).trace := by
  have hu := fun (y : Plane) (_ : y ∈ K) => (tests_smooth u).contDiffAt (x:=y)
  have hk := (smooth_lift P hφ hu).1
  rw [← field_eq P hφ hp hu, weighted_eq_lap hφ hp hk (mix_smooth hφ h₀ t 0)
    (path_det P hφ),lap_eq_trace hφ hk]

include P hφ hp h₀ hw hq in
theorem exists_pullback : ∃ D : tests → L K ℝ, PullbackOperator K φ p D := by
  have h (u : tests) := path_representative P hφ h₀
    (weighted_smooth (mix_smooth hφ h₀ t 0)
      (smooth_lift P hφ (T:=u.val) (fun _ _ => (tests_smooth u).contDiffAt)).2).continuous
    (weighted_bound (test_lift_bounded P hφ W hw hq u) (path_weight_bound P hφ h₀))
  choose D hD using h
  refine ⟨D,fun u => ?_⟩
  filter_upwards [hD u] with x hx
  exact hx.trans (weighted_trace P hφ hp h₀ u x)

#print axioms pairing_factor
#print axioms test_pairing
#print axioms test_lift_bounded
#print axioms weighted_trace
#print axioms exists_pullback
end PolarVolumes.Linearization.Model
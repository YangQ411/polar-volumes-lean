import Results.NewtonProfile
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
abbrev first := fderiv ℝ profile
abbrev second := fderiv ℝ first

theorem first_smooth : ContDiff ℝ ∞ first := profile_smooth.fderiv_right (by simp)
theorem second_smooth : ContDiff ℝ ∞ second := first_smooth.fderiv_right (by simp)

theorem first_compact : HasCompactSupport first := profile_compact.fderiv ℝ
theorem second_compact : HasCompactSupport second := first_compact.fderiv ℝ

lemma scale_D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (hg : Differentiable ℝ g) (r : ℝ) (n : ℕ) (x : E) :
    fderiv ℝ (fun a : E => r^n • g (r • a)) x = r^(n+1) • fderiv ℝ g (r • x) := by
  let A := r • (ContinuousLinearMap.id ℝ E)
  have h := ((hg (A x)).hasFDerivAt.comp x A.hasFDerivAt).const_smul (r^n)
  rw [show fderiv ℝ (fun a : E => r^n • g (r • a)) x = _ from h.fderiv]
  ext w
  simp [A,pow_succ,mul_smul]

theorem first_eq (j : ℕ) (x : E) :
    fderiv ℝ (part j) x = ((2:ℝ)^j)^3 • first (((2:ℝ)^j) • x) :=
  scale_D profile (profile_smooth.differentiable (by simp)) _ 2 x

theorem second_eq (j : ℕ) (x : E) :
    fderiv ℝ (fderiv ℝ (part j)) x = ((2:ℝ)^j)^4 • second (((2:ℝ)^j) • x) := by
  rw [funext (first_eq j)]
  exact scale_D first (first_smooth.differentiable (by simp)) _ 3 x

lemma smooth_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] {g : E → F} (hd : ContDiff ℝ ∞ g) (u : F) (hu : ∀ x, 1 < ‖x‖ → g x = u) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, ‖g x‖ ≤ B) ∧ (∀ x y, ‖g x - g y‖ ≤ B * ‖x-y‖) := by
  let f := fun x => g x - u
  have hk : HasCompactSupport f := by
    refine (isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure ?_
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (by simp [f,hu x h])
  have hf : ContDiff ℝ ∞ f := hd.sub contDiff_const
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuous hf.continuous
  obtain ⟨c,hc⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  let D := max (b + ‖u‖) c
  have h' (x : E) : ‖g x‖ ≤ D := by
    have h := norm_add_le (f x) u
    rw [show f x + u = g x from sub_add_cancel _ _] at h
    exact h.trans ((add_le_add (hb x) le_rfl).trans (le_max_left _ _))
  refine ⟨D,(norm_nonneg _).trans (h' 0),h',?_⟩
  intro x y
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => (hc z).trans (show c ≤ D from le_max_right _ _)) (convex_univ) (mem_univ y) (mem_univ x)
  simpa [f] using h

theorem profile_disk {x : E} (hx : second x ≠ 0) : ‖x‖ ≤ 1 := by
  have ht : x ∈ tsupport second := subset_closure hx
  have hm : x ∈ tsupport first := tsupport_fderiv_subset ℝ ht
  have h := profile_support (tsupport_fderiv_subset ℝ hm)
  simpa [mem_closedBall] using h

theorem directional_zero (v w : E) : ∫ x, second x v w = 0 := by
  let g : E → ℝ := fun x => first x w
  have gd : ContDiff ℝ ∞ g := first_smooth.clm_apply contDiff_const
  have gs : HasCompactSupport g := first_compact.comp_left (g := fun L : Grad E => L w) rfl
  have e (x : E) : fderiv ℝ g x v = second x v w := by
    unfold g
    rw [fderiv_clm_apply (first_smooth.differentiable (by simp) x) (differentiableAt_const w)]
    simp [second]
  have hi : Integrable (fun x => second x v w) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (second_smooth.continuous.clm_apply continuous_const).clm_apply continuous_const
    · exact second_compact.comp_left (g := fun A : Hess E => A v w) rfl
  have hi' : Integrable g := gd.continuous.integrable_of_hasCompactSupport gs
  have hv := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=fun _ : E => (1:ℝ)) (g:=g) (v:=v)
    (by simp) (by simpa [e] using hi) (by simpa using hi')
    (fun _ _ => differentiableAt_const _) (fun x _ => gd.differentiable (by simp) x)
  simpa [e] using hv

theorem dimfour : Module.finrank ℝ E = 4 := by simp [E]

lemma abstract_annuli {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (g : X → Hess X) (hd : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hs : ∀ x : X, g x ≠ 0 → ‖x‖ ≤ 1)
    (hi : ∀ v w, ∫ x, g x v w ∂μ = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v w : X,
      Annuli μ (scaledShell (fun x => g (-x) v w)) (A*‖v‖*‖w‖) := by
  obtain ⟨B,hB,hsize,hlip⟩ := smooth_bounds (E:=X) (F:=Hess X) (g:=g) hd
    (0 : Hess X) (fun x hx => by
      by_contra ne
      exact hx.not_ge (hs x ne))
  refine ⟨shellVolume μ * B, mul_nonneg measureReal_nonneg hB,?_⟩
  intro v w
  let k := fun x : X => g (-x) v w
  have bound (T : Hess X) : |T v w| ≤ ‖T‖*‖v‖*‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact ((T v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _))
  rw [mul_assoc (shellVolume _) B,mul_assoc (shellVolume _)]
  refine scaled_annuli μ k (by positivity) ?_ ?_ ?_ ?_
  · intro x hx
    have h : g (-x) ≠ 0 := fun e => hx (by simp [k,e])
    simpa using hs _ h
  · exact (integral_neg_eq_self (fun x => g x v w) μ).trans (hi v w)
  · intro x
    exact (bound _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsize _) (norm_nonneg _)) (norm_nonneg _))
  · intro a b
    have h := (bound (g (-a) - g (-b))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)) (norm_nonneg _))
    change |k a - k b| ≤ B * ‖-a - -b‖ * ‖v‖ * ‖w‖ at h
    rw [neg_sub_neg,norm_sub_rev,← dist_eq_norm] at h
    exact h.trans (le_of_eq (by ring))

theorem annular_hessian : ∃ A : ℝ, 0 ≤ A ∧ ∀ v w : E,
    Annuli volume (fun n x z => fderiv ℝ (fderiv ℝ (part n)) (x-z) v w)
      (A*‖v‖*‖w‖) := by
  obtain ⟨A,hA,ha⟩ := abstract_annuli volume second second_smooth second_compact
    (fun _ hx => profile_disk hx) directional_zero
  refine ⟨A,hA,?_⟩
  intro v w
  have he : (fun n x z => fderiv ℝ (fderiv ℝ (part n)) (x-z) v w) =
      scaledShell (fun x => second (-x) v w) := by
    funext n x z
    simp only [second_eq,scaledShell,dimfour,← smul_neg,neg_sub,smul_apply,smul_eq_mul]
  rw [he]
  exact ha v w

#print axioms first_eq
#print axioms second_eq
#print axioms directional_zero
#print axioms annular_hessian
end PolarVolumes.Schauder.Newton

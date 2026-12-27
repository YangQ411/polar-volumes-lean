import Results.OperatorGraphPolynomialShift
noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Set Filter Transverse Linearization Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace
variable {V H : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B] (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B)
  (hw : Continuous W) {D : tests → L K ℝ}

theorem polynomial_dense (hs : TestGraph hk W hw D)
    (d : Gap.I → Gap.I → poly)
    (hd : ∀ r : ℝ, 0 < r → DenseRange (fun u => r • massMap hk u + massMap hk (elliptic d u)))
    {ε C : ℝ} (hε : ε < 1)
    (he : ∀ u : poly, ‖massMap hk (elliptic d u) + D (incl u)‖^2 ≤
      ε * ‖D (incl u)‖^2 + C * ‖derivL W hk hw (incl u)‖^2) :
    DenseRange (fun u => massMap hk u - D (incl u)) := by
  let a := max ε (1/2)
  have ha : 0 < a := lt_max_of_lt_right (by norm_num)
  have ha' : Real.sqrt a < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by
    rw [one_pow]
    exact max_lt hε (by norm_num))
  let r := max 1 C
  have hr : 1 ≤ r := le_max_left _ _
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hb : C ≤ a * (2*r) := (le_max_right 1 C).trans (by
    calc
      r = 1/2 * (2*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hd' : DenseRange (shifted hk W hw hs r) := by
    apply dense_perturb _ _ (hd r hr') ha'
    intro u
    have h : r • massMap hk u + massMap hk (elliptic d u) - shifted hk W hw hs r u =
        massMap hk (elliptic d u) + D (incl u) := by
      change _ - (r • massMap hk u - D (incl u)) = _
      abel
    rw [h]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ha.le,shift_norm]
    refine (he u).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left ε (1/2)) (sq_nonneg ‖D (incl u)‖)
    have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖derivL W hk hw (incl u)‖)
    have h₃ := mul_nonneg ha.le (mul_nonneg (sq_nonneg r) (sq_nonneg ‖massMap hk u‖))
    unfold a at *
    linarith only [h₁,h₂,h₃]
  have h := shift_down hk W hw hs hr hd'
  have h1 : ⇑(shifted hk W hw hs 1) = fun u => massMap hk u - D (incl u) := by
    funext u
    change (1:ℝ) • massMap hk u - D (incl u) = _
    rw [one_smul]
  rwa [h1] at h

def PolynomialApproximation (D : tests → L K ℝ) : Prop :=
  ∀ x G, WeakGraph hk W hw x G → ∃ u : ℕ → poly,
    Tendsto (fun n => test (A hk) (derivL W hk hw) (incl (u n))) atTop (𝓝 x) ∧
    Tendsto (fun n => massMap hk (u n)) atTop (𝓝 (J hk W hw x)) ∧
    Tendsto (fun n => D (incl (u n))) atTop (𝓝 G)

theorem polynomial_approximation (hs : TestGraph hk W hw D)
    (hd : DenseRange (fun u => massMap hk u - D (incl u))) :
    PolynomialApproximation hk W hw D := by
  intro x G hg
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp (hd (J hk W hw x - G))
  choose u hu using hv
  have h₀ : Tendsto (fun n => test (A hk) (derivL W hk hw) (incl (u n))) atTop (𝓝 x) := by
    have h := ((resolvent hk W hw).continuous.tendsto _).comp hv'
    rw [← (weakGraph_iff_resolvent hk W hw x G).mp hg] at h
    apply h.congr'
    refine Eventually.of_forall fun n => ?_
    rw [Function.comp_apply,← hu n]
    exact ((weakGraph_iff_resolvent hk W hw _ _).mp (hs (incl (u n)))).symm
  have h₁ : Tendsto (fun n => massMap hk (u n)) atTop (𝓝 (J hk W hw x)) :=
    ((J hk W hw).continuous.tendsto _).comp h₀
  refine ⟨u,h₀,h₁,?_⟩
  have ht := h₁.sub hv'
  rw [sub_sub_cancel] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  change massMap hk (u n) - v n = D (incl (u n))
  rw [← hu n]
  exact sub_sub_cancel _ _

theorem PolynomialApproximation.toApproximation (h : PolynomialApproximation hk W hw D) :
    Approximation hk W hw D := by
  intro x G hg
  obtain ⟨u,hu,hv,hw'⟩ := h x G hg
  exact ⟨fun n => incl (u n),hu,hv,hw'⟩

#print axioms polynomial_dense
#print axioms polynomial_approximation
#print axioms PolynomialApproximation.toApproximation
end PolarVolumes.PolyCore
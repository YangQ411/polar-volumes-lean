import Results.WeakCosineLimit

noncomputable section
namespace PolarVolumes.Linearization.Cosine
open Filter Finset Set
open scoped Topology RealInnerProductSpace

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (T : V →ₗ[ℝ] V) (j : V →ₗ[ℝ] H)
variable {a : ℝ} {h : H}

lemma pair_term (he : ∀ v, ⟪j (T v),h⟫ = -a * ⟪j v,h⟫)
    (u : V) (n : ℕ) : ⟪j (term T u n),h⟫ = a^n * ⟪j u,h⟫ := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [term_succ,map_neg,inner_neg_left,he,ih,pow_succ]
    ring

lemma lower_sum {s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    1 + s^2/2*a ≤ ∑ k ∈ Finset.range (n+1+1), coeff (2*k) s * a^k := by
  induction n with
  | zero =>
    norm_num [Finset.sum_range_succ,coeff,Nat.factorial]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (by unfold coeff; positivity))

lemma lower_pair {s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (he : ∀ v, ⟪j (T v),h⟫ = -a * ⟪j v,h⟫) (u : V) (N : ℕ) :
    ((1 + s^2/2*a)*|⟪j u,h⟫|)^2 ≤ ‖h‖^2 * ‖j (cosine T u (N+1) s)‖^2 := by
  have hpair : ⟪j (cosine T u (N+1) s),h⟫ =
      (∑ k ∈ Finset.range (N+1+1), coeff (2*k) s * a^k) * ⟪j u,h⟫ := by
    rw [cosine,map_sum,sum_inner,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [map_smul,real_inner_smul_left,pair_term T j he,mul_assoc])
  have hh := abs_real_inner_le_norm (j (cosine T u (N+1) s)) h
  rw [hpair,abs_mul,mul_comm ‖j _‖] at hh
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hh) _
  exact mul_le_mul_of_nonneg_right ((lower_sum ha hs N).trans (le_abs_self _)) (abs_nonneg _)

theorem orthogonal_zero (hj : DenseRange j)
    (hsym : ∀ x y, ⟪j (T x),j y⟫ = ⟪j x,j (T y)⟫)
    (hpos : ∀ x, 0 ≤ ⟪j (T x),j x⟫)
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖j (T^[n] u)‖ ≤ C * R^n * ((2*n).factorial : ℝ))
    (ha : 0 < a) (he : ∀ v, ⟪j (T v),h⟫ = -a * ⟪j v,h⟫) : h = 0 := by
  obtain ⟨s,hs,hr⟩ : ∃ s : ℝ, 0 < s ∧ R*s^2 < 1 := by
    have hc : Continuous (fun r : ℝ => R*r^2) := by fun_prop
    have ht := hc.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0)
    have hm : ∀ᶠ r in 𝓝[>] (0:ℝ), R*r^2 < 1 := ht.eventually (gt_mem_nhds (by norm_num))
    have hh0 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    exact (hh0.and hm).exists
  have bound (x : H) : ((1+s^2/2*a)*|⟪x,h⟫|)^2 ≤ ‖h‖^2 * ‖x‖^2 := by
    refine hj.induction_on (p:=fun y => ((1+s^2/2*a)*|⟪y,h⟫|)^2 ≤ ‖h‖^2 * ‖y‖^2) x
      (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro u
    obtain ⟨C,hC,hb'⟩ := hb u
    exact cosine_contract T j u hC hR hb' hs hr hsym hpos (sq_nonneg _) (lower_pair T j ha hs he u)
  have hh := bound h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),mul_pow,← sq] at hh
  by_contra hn
  have hp : 1 < (1+s^2/2*a)^2 := by
    have h1 : 1 < 1+s^2/2*a := lt_add_of_pos_right _ (by positivity)
    nlinarith
  have hlt := mul_lt_mul_of_pos_right hp (by positivity : 0 < (‖h‖^2)^2)
  rw [one_mul] at hlt
  exact hlt.not_ge hh

/-- Common factorial growth of the iterates implies dense range at every
positive shift. Only finite Taylor polynomials are used in the domain. -/
theorem dense_shift [CompleteSpace H] (hj : DenseRange j)
    (hsym : ∀ x y, ⟪j (T x),j y⟫ = ⟪j x,j (T y)⟫)
    (hpos : ∀ x, 0 ≤ ⟪j (T x),j x⟫)
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖j (T^[n] u)‖ ≤ C * R^n * ((2*n).factorial : ℝ))
    {a : ℝ} (ha : 0 < a) : DenseRange (fun u => a • j u + j (T u)) := by
  let U : V →ₗ[ℝ] H := a • j + j.comp T
  let K := LinearMap.range U
  have horth : Kᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    refine orthogonal_zero T j hj hsym hpos hR hb ha ?_
    intro v
    have hv := (K.mem_orthogonal y).mp hy (U v) ⟨v,rfl⟩
    change ⟪a • j v + j (T v),y⟫ = 0 at hv
    rw [inner_add_left,real_inner_smul_left] at hv
    linarith only [hv]
  have hc : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,horth,Submodule.bot_orthogonal_eq_top]
  rw [denseRange_iff_closure_range]
  change (K.topologicalClosure : Set H) = Set.univ
  rw [hc]
  rfl

#print axioms dense_shift
end PolarVolumes.Linearization.Cosine

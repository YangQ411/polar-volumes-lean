import Results.LiftMatrix

noncomputable section
namespace PolarVolumes.LocalLift
open Matrix Filter Topology Set Metric

variable {n m X : Type} [Fintype n] [Fintype m] [DecidableEq n]
  [TopologicalSpace X] {K : Set X}

/-- The spherical quotient uses the Euclidean quadratic form in the denominator,
although the sphere used for normalization may be for the sup norm. -/
def quotient (A : Matrix n n ℝ) (v : n → ℝ) : ℝ := (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ v)

theorem dot_positive {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa using (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef).dotProduct_mulVec_pos hv

theorem quotient_pos {A : Matrix n n ℝ} (ha : A.PosDef) {v : n → ℝ} (hv : v ≠ 0) :
    0 < quotient A v := by
  exact div_pos (by simpa using ha.dotProduct_mulVec_pos hv) (dot_positive hv)

omit [DecidableEq n] in
theorem quotient_smul (A : Matrix n n ℝ) (v : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    quotient A (c • v) = quotient A v := by
  simp only [quotient, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]

theorem quotient_continuous {A : X → Matrix n n ℝ} (ha : ContinuousOn A K) :
    ContinuousOn (fun x : X × (n → ℝ) => quotient (A x.1) x.2)
      (K ×ˢ sphere (0 : n → ℝ) 1) := by
  have c : Continuous (fun p : Matrix n n ℝ × (n → ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have ca : ContinuousOn (fun x : X × (n → ℝ) => A x.1) (K ×ˢ sphere (0 : n → ℝ) 1) :=
    ha.comp continuous_fst.continuousOn fun _ h => h.1
  refine (c.comp_continuousOn (ca.prodMk continuous_snd.continuousOn)).div
    (continuous_snd.dotProduct continuous_snd).continuousOn ?_
  intro x hx
  apply (dot_positive ?_).ne'
  intro he
  have := hx.2
  simp [he] at this

/-- Two-sided Euclidean energy bounds for all vectors on a compact patch. -/
theorem compact_posDef {A : X → Matrix n n ℝ} (hk : IsCompact K) (ha : ContinuousOn A K)
    (hp : ∀ x ∈ K, (A x).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, ∀ v : n → ℝ,
      a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((A x) *ᵥ v) ∧ v ⬝ᵥ ((A x) *ᵥ v) ≤ b * (v ⬝ᵥ v) := by
  let U := K ×ˢ sphere (0 : n → ℝ) 1
  let f := fun x : X × (n → ℝ) => quotient (A x.1) x.2
  have hu : IsCompact U := hk.prod (isCompact_sphere _ _)
  have hpos : ∀ x ∈ U, 0 < f x := by
    intro x hx
    apply quotient_pos (hp _ hx.1)
    intro he
    have := hx.2
    simp [he] at this
  have bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ U, a ≤ f x ∧ f x ≤ b := by
    by_cases hs : U.Nonempty
    · obtain ⟨p,hp',hmin⟩ := hu.exists_isMinOn hs (quotient_continuous ha)
      obtain ⟨q,hq,hmax⟩ := hu.exists_isMaxOn hs (quotient_continuous ha)
      exact ⟨f p,f q,hpos _ hp',hpos _ hq,fun _ hx => ⟨hmin hx,hmax hx⟩⟩
    · exact ⟨1,1,one_pos,one_pos,fun x hx => (hs ⟨x,hx⟩).elim⟩
  obtain ⟨a,b,ha',hb,h⟩ := bounds
  refine ⟨a,b,ha',hb,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_ne_zero_iff.mpr hv
  have hu' : ‖v‖⁻¹ • v ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  have h' := h (x, ‖v‖⁻¹ • v) ⟨hx,hu'⟩
  change a ≤ quotient (A x) (‖v‖⁻¹ • v) ∧ quotient (A x) (‖v‖⁻¹ • v) ≤ b at h'
  rw [quotient_smul _ _ (inv_ne_zero hn), quotient] at h'
  exact ⟨(le_div_iff₀ (dot_positive hv)).mp h'.1, (div_le_iff₀ (dot_positive hv)).mp h'.2⟩

/-- Uniform ellipticity for a family and its inverse with the same constants. -/
theorem compact_elliptic {A : X → Matrix n n ℝ} (hk : IsCompact K) (ha : ContinuousOn A K)
    (hp : ∀ x ∈ K, (A x).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, ∀ v : n → ℝ,
      (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((A x) *ᵥ v) ∧ v ⬝ᵥ ((A x) *ᵥ v) ≤ b * (v ⬝ᵥ v)) ∧
      (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((A x)⁻¹ *ᵥ v) ∧ v ⬝ᵥ ((A x)⁻¹ *ᵥ v) ≤ b * (v ⬝ᵥ v)) := by
  have hi : ContinuousOn (fun x => (A x)⁻¹) K := by
    intro x hx
    have hc : ContinuousAt Ring.inverse (A x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hp x hx).det_pos.ne'
    exact (continuousAt_matrix_inv _ hc).comp_continuousWithinAt (ha x hx)
  obtain ⟨a,b,ha',hb,h⟩ := compact_posDef hk ha hp
  obtain ⟨c,d,hc,hd,g⟩ := compact_posDef hk hi (fun x hx => (hp x hx).inv)
  refine ⟨min a c,max b d,lt_min ha' hc,lt_max_of_lt_left hb,?_⟩
  intro x hx v
  have hv : 0 ≤ v ⬝ᵥ v := by
    by_cases h0 : v = 0
    · simp [h0]
    exact (dot_positive h0).le
  exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hv).trans (h x hx v).1,
    (h x hx v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)⟩,
    ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hv).trans (g x hx v).1,
    (g x hx v).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)⟩⟩

set_option maxHeartbeats 800000 in
/-- Both ellipticity estimates on any fixed compact patch where the lifted
coefficient has been proved pointwise positive definite. -/
theorem block_elliptic {L : X → Matrix m n ℝ} {S : X → Matrix m m ℝ}
    (hk : IsCompact K) (hl : ContinuousOn L K) (hs : ContinuousOn S K)
    (hp : ∀ x ∈ K, (block (L x) (S x)).PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ K, ∀ v : n → ℝ,
      (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (block (L x) (S x) *ᵥ v) ∧
        v ⬝ᵥ (block (L x) (S x) *ᵥ v) ≤ b * (v ⬝ᵥ v)) ∧
      (a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((block (L x) (S x))⁻¹ *ᵥ v) ∧
        v ⬝ᵥ ((block (L x) (S x))⁻¹ *ᵥ v) ≤ b * (v ⬝ᵥ v)) := by
  have hc : Continuous (fun p : Matrix m n ℝ × Matrix m m ℝ => block p.1 p.2) :=
    continuous_const.add ((continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul continuous_fst)
  have hu := hc.comp_continuousOn (hl.prodMk hs)
  exact compact_elliptic (A := fun x => block (L x) (S x)) hk hu hp

#print axioms dot_positive
#print axioms quotient_pos
#print axioms quotient_smul
#print axioms quotient_continuous
#print axioms compact_posDef
#print axioms compact_elliptic
#print axioms block_elliptic

end PolarVolumes.LocalLift

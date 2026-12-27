import Results.OperatorGraphPolynomial
import Results.OperatorGraph
noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Set Filter Transverse Linearization Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace
variable {V H : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

theorem dense_by_orthogonal (T : V →ₗ[ℝ] H)
    (h : ∀ y : H, (∀ u, ⟪T u,y⟫ = 0) → y = 0) : DenseRange T := by
  change Dense (T.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  let : CompleteSpace ↥(T.range.topologicalClosure) :=
    T.range.isClosed_topologicalClosure.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  apply h
  intro u
  exact (Submodule.mem_orthogonal _ _).mp hy (T u)
    (T.range.le_topologicalClosure ⟨u,rfl⟩)

/-- Relative error measured against the desired operator. -/
theorem dense_perturb (R : V → H) (T : V →ₗ[ℝ] H) (hd : DenseRange R)
    {δ : ℝ} (hδ : δ < 1) (he : ∀ u, ‖R u - T u‖ ≤ δ * ‖T u‖) : DenseRange T := by
  apply dense_by_orthogonal
  intro y hy
  by_contra hn
  let a := max δ 0
  have ha : 0 ≤ a := le_max_right _ _
  have ha' : 0 < 1 - a := sub_pos.mpr (max_lt hδ zero_lt_one)
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp (hd y) _ (mul_pos ha' (norm_pos_iff.mpr hn))
  rw [dist_comm,dist_eq_norm] at hu
  have h := norm_sub_sq_eq_norm_sq_add_norm_sq_real (hy u)
  have hb : ‖T u‖ ≤ ‖T u - y‖ := by nlinarith [norm_nonneg (T u - y),sq_nonneg ‖y‖]
  have hc : ‖y‖ ≤ ‖T u - y‖ := by nlinarith [norm_nonneg (T u - y),sq_nonneg ‖T u‖]
  have hd' := (he u).trans (mul_le_mul (le_max_left δ 0) hb (norm_nonneg _) ha)
  have htri := norm_sub_le_norm_sub_add_norm_sub (T u) (R u) y
  rw [norm_sub_rev (T u) (R u)] at htri
  linarith only [hu,htri,hd',mul_le_mul_of_nonneg_left hc ha'.le]

/-- Relative error measured against the known dense operator. -/
theorem dense_perturb' (R : V → H) (T : V →ₗ[ℝ] H) (hd : DenseRange R)
    {δ : ℝ} (hδ : δ < 1) (he : ∀ u, ‖R u - T u‖ ≤ δ * ‖R u‖) : DenseRange T := by
  apply dense_by_orthogonal
  intro y hy
  have hc : IsClosed {x : H | inner ℝ x y ≤ δ * ‖x‖ * ‖y‖} :=
    isClosed_le (continuous_id.inner continuous_const)
      ((continuous_const.mul continuous_id.norm).mul continuous_const)
  have h : ⟪y,y⟫ ≤ δ * ‖y‖ * ‖y‖ := by
    refine closure_minimal ?_ hc (hd y)
    rintro _ ⟨u,rfl⟩
    have hh := (real_inner_le_norm (R u - T u) y).trans
      (mul_le_mul_of_nonneg_right (he u) (norm_nonneg _))
    rw [inner_sub_left,hy,sub_zero] at hh
    exact hh
  rw [real_inner_self_eq_norm_sq] at h
  by_contra hn
  nlinarith only [h,mul_pos (sub_pos.mpr hδ) (sq_pos_of_pos (norm_pos_iff.mpr hn))]

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B] (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B)
  (hw : Continuous W) {D : tests → L K ℝ}

lemma ext_mass (x y : L K ℝ) (h : ∀ u, ⟪x,A hk u⟫ = ⟪y,A hk u⟫) : x = y := by
  apply ext_inner_right ℝ
  intro z
  have hc : IsClosed {w : L K ℝ | ⟪x,w⟫ = ⟪y,w⟫} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  refine closure_minimal ?_ hc (massMap_dense hk z)
  rintro _ ⟨u,rfl⟩
  exact h (incl u)

lemma test_dual (hs : TestGraph hk W hw D) (u v : tests) :
    ⟪D u,A hk v⟫ = -⟪derivL W hk hw u,derivL W hk hw v⟫ := by
  have h := hs u v
  rw [J,test_energy] at h
  exact h.symm

def testOp (hs : TestGraph hk W hw D) : tests →ₗ[ℝ] L K ℝ where
  toFun := D
  map_add' u v := by
    apply ext_mass hk
    intro z
    rw [test_dual hk W hw hs,map_add,inner_add_left,neg_add,inner_add_left,
      test_dual hk W hw hs,test_dual hk W hw hs]
  map_smul' c u := by
    apply ext_mass hk
    intro z
    simp only [test_dual hk W hw hs,map_smul,real_inner_smul_left,RingHom.id_apply,mul_neg]

def shifted (hs : TestGraph hk W hw D) (r : ℝ) : poly →ₗ[ℝ] L K ℝ :=
  r • massMap hk - (testOp hk W hw hs).comp incl

theorem shift_norm (hs : TestGraph hk W hw D) (r : ℝ) (u : poly) :
    ‖shifted hk W hw hs r u‖^2 = r^2 * ‖massMap hk u‖^2 +
      2*r*‖derivL W hk hw (incl u)‖^2 + ‖D (incl u)‖^2 := by
  change ‖r • A hk (incl u) - D (incl u)‖^2 = _
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_comm,test_dual hk W hw hs,
    real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  change _ = r^2 * ‖A hk (incl u)‖^2 + _ + _
  ring

theorem shift_down (hs : TestGraph hk W hw D) {r : ℝ} (hr : 1 ≤ r)
    (hd : DenseRange (shifted hk W hw hs r)) : DenseRange (shifted hk W hw hs 1) := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  apply dense_perturb' _ _ hd (δ:=(r-1)/r) ((div_lt_iff₀ hr').mpr (by linarith))
  intro u
  have hn : r * ‖massMap hk u‖ ≤ ‖shifted hk W hw hs r u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [shift_norm,mul_pow]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  change ‖(r • massMap hk u - D (incl u)) - ((1:ℝ) • massMap hk u - D (incl u))‖ ≤ _
  rw [sub_sub_sub_cancel_right,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (div_nonneg (sub_nonneg.mpr hr) hr'.le))
  rw [← mul_assoc,div_mul_cancel₀ _ hr'.ne']

#print axioms dense_by_orthogonal
#print axioms dense_perturb
#print axioms dense_perturb'
#print axioms testOp
#print axioms shift_norm
#print axioms shift_down
end PolarVolumes.PolyCore
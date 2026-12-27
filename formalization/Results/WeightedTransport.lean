import Results.WeightedIdentity

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {V : VF} {φ φ₀ w k T : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}

def tr (φ : Plane → ℝ) (x : Plane) := Hess φ x 0 0 + Hess φ x 1 1

lemma entry_bound (hp : Positive φ) (hs : ContDiff ℝ ∞ φ) (x : Plane) :
    0 < tr φ x ∧ ∀ i j, ‖Hess φ x i j‖ ≤ tr φ x := by
  have h := (positive_det hs hp x).1
  have h' : 0 < Hess φ x 1 1 := by
    simpa [Q,Fin.sum_univ_two] using hp x ![0,1]
      (fun he => by have := congrFun he 1; simp at this)
  have b : Hess φ x 1 0 = Hess φ x 0 1 := commute hs x 0 1
  have h₁ := hp x ![1,1] (fun he => by have := congrFun he 1; simp at this)
  have h₂ := hp x ![-1,1] (fun he => by have := congrFun he 1; simp at this)
  simp [Q,Fin.sum_univ_two,b] at h₁ h₂
  refine ⟨add_pos h h',fun i j => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  unfold tr
  fin_cases i <;> fin_cases j <;> constructor <;> linarith!

lemma small_times {g h : Plane → ℝ} (hg : Integrable g) (hp : ∀ x, 0 ≤ g x)
    (ch : Continuous h) {C : ℝ} (b : ∀ x, ‖h x‖ ≤ C) :
    Integrable (fun x => g x * h x) := by
  apply (hg.mul_const C).mono' (hg.aestronglyMeasurable.mul ch.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_left (b x) (hp x)

lemma tr_mass (hw : ContDiff ℝ ∞ w) (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hi : Integrable (density w)) (hb : ∃ C : ℝ, ∀ i x, ‖D i w x‖ ≤ C)
    (hb' : ∃ C : ℝ, ∀ i x, ‖D i φ x‖ ≤ C) :
    Integrable (fun x => density w x * tr φ x) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨N,hN⟩ := hb'
  let Y : VF := fun i x => density w x * D i φ x
  let B := fun x => 3 * (D 0 w x * D 0 φ x + D 1 w x * D 1 φ x)
  have cy : Smooth Y := fun i => (density_smooth hw).mul (D_inf hφ i)
  have iy (i) : Integrable (Y i) := small_times hi (fun x => (density_pos _ x).le)
    (D_inf hφ i).continuous (hN i)
  have cb : Continuous B := continuous_const.mul
    ((((D_inf hw 0).continuous).mul (D_inf hφ 0).continuous).add
    ((D_inf hw 1).continuous.mul (D_inf hφ 1).continuous))
  have hb (x) : ‖B x‖ ≤ ‖(3:ℝ)‖ * (M*N+M*N) := by
    have h (i : I) : ‖D i w x * D i φ x‖ ≤ M*N := by
      rw [norm_mul]
      exact mul_le_mul (hM i x) (hN i x) (norm_nonneg _) ((norm_nonneg _).trans (hM i x))
    rw [show B x = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h 0) (h 1)))
      (norm_nonneg _)
  have ib := small_times hi (fun x => (density_pos _ x).le) cb hb
  have he (x : Plane) : div Y x = density w x * tr φ x - density w x * B x := by
    have h (i) : D i (Y i) x =
        density w x * (-3 * D i w x) * D i φ x + density w x * D i (D i φ) x := by
      unfold Y
      rw [d_mul ((density_smooth hw).differentiable (by simp)) (D_diff hφ i),density_D hw]
    rw [div,h,h]
    unfold B tr Hess
    ring
  exact (balance cy iy ((density_smooth hw).continuous.mul cb) ib
    (fun x => mul_nonneg (density_pos _ _).le (entry_bound hp hφ x).1.le) he).1

lemma path_tr_mass (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) :
    Integrable (fun x => density (mix φ φ₀ t 0) x * tr φ x) := by
  apply tr_mass (mix_smooth hφ h₀ _ _) hφ hp (field_mass P) (path_weight_bound P hφ h₀)
  obtain ⟨C,hC⟩ := P.compact.exists_bound_of_continuousOn (f:=fun x => x) continuousOn_id
  exact ⟨C,fun i x => by
    rw [directional_D hφ P.grad]
    exact (norm_le_pi_norm (p x) i).trans (hC _ (interior_subset (P.image ▸ mem_range_self x)))⟩

def lift (T : Plane → ℝ) (p : Plane → Plane) : VF := fun i => D i T ∘ p

lemma grad_smooth (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ p := by
  apply contDiff_pi.mpr
  intro i
  rw [show (fun x => p x i) = D i φ from (funext (directional_D hφ P.grad i)).symm]
  exact D_inf hφ i

lemma smooth_lift (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hT : ∀ q ∈ K, ContDiffAt ℝ ∞ T q) : ContDiff ℝ ∞ (T ∘ p) ∧ Smooth (lift T p) := by
  have h (x) := hT (p x) (interior_subset (P.image ▸ mem_range_self x))
  have c := grad_smooth P hφ
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun x => (h x).comp x c.contDiffAt
  intro i
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hh : ContDiffAt ℝ ∞ (D i T) (p x) :=
    ((h x).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact hh.comp x c.contDiffAt

lemma decomp (L : Plane →L[ℝ] ℝ) (u : Plane) :
    L u = L (e 0) * u 0 + L (e 1) * u 1 := by
  have h : u = u 0 • e 0 + u 1 • e 1 := plane_ext (by simp [e]) (by simp [e])
  conv_lhs => rw [h]
  simp [mul_comm]

lemma chain_rule (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (x : Plane) (d : DifferentiableAt ℝ T (p x)) (j : I) :
    D j (T ∘ p) x = D 0 T (p x) * Hess φ x 0 j + D 1 T (p x) * Hess φ x 1 j := by
  have h (i) : fderiv ℝ p x (e j) i = Hess φ x i j := by
    rw [Hess,show D i φ = (fun y => p y i) from funext (directional_D hφ P.grad i)]
    unfold D
    exact (DFunLike.congr_fun
      ((hasFDerivAt_apply (𝕜 := ℝ) i (p x)).comp x (P.smooth x).hasFDerivAt).fderiv _).symm
  rw [D,fderiv_comp x d (P.smooth x),ContinuousLinearMap.comp_apply,decomp,h,h]
  rfl

lemma transported (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hT : ∀ q ∈ K, ContDiffAt ℝ ∞ T q) (i : I) :
    D i (T ∘ p) = action φ (lift T p) i := by
  funext x
  have h := hT (p x) (interior_subset (P.image ▸ mem_range_self x))
  rw [chain_rule P hφ x (h.differentiableAt (by simp))]
  simp only [action,Hess,lift,Function.comp_apply,commute hφ x i 0,commute hφ x i 1]
  ring

lemma field_eq (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (hT : ∀ q ∈ K, ContDiffAt ℝ ∞ T q) :
    gradField φ (T ∘ p) = lift T p := by
  funext i x
  have hn : determinant φ x ≠ 0 := (positive_det hφ hp x).2.ne'
  have hs : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  rw [gradField,div_eq_iff hn]
  fin_cases i <;> simp [cof,transported P hφ hT,action,hs,determinant] <;> ring

lemma lift_flux_int (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀)
    (hT : ∀ q ∈ K, ContDiffAt ℝ ∞ T q) (i : I) :
    Integrable (flux (mix φ φ₀ t 0) (lift T p) i) := by
  let w := mix φ φ₀ t 0
  let V := lift T p
  have hv := (smooth_lift P hφ hT).2
  have hD (j : I) (q : Plane) (hq : q ∈ K) : ContDiffAt ℝ ∞ (D j T) q :=
    ((hT q hq).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have b (l : I) : ∃ M : ℝ, ∀ q ∈ K, ‖Hess T q i l‖ ≤ M := by
    apply P.compact.exists_bound_of_continuousOn (f:=fun q => Hess T q i l)
    intro q hq
    exact (((hD i q hq).fderiv_right (m:=1) (by simp)).clm_apply
      (contDiffAt_const (c:=e l))).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := b 0
  obtain ⟨B,hB⟩ := b 1
  have prod (j : I) : ∃ C : ℝ, ∀ x, ‖D j (V i) x * V j x‖ ≤ tr φ x * C := by
    obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn
      (f:=D j T) (fun q hq => (hD j q hq).continuousAt.continuousWithinAt)
    refine ⟨(A+B)*M,fun x => ?_⟩
    have hx : p x ∈ K := interior_subset (P.image ▸ mem_range_self x)
    have h' (a : ℝ) (l : I) (ha : ‖Hess T (p x) i l‖ ≤ a) :
        ‖D l (D i T) (p x) * Hess φ x l j‖ ≤ tr φ x * a := by
      rw [norm_mul,mul_comm]
      exact mul_le_mul ((entry_bound hp hφ x).2 l j) ha (norm_nonneg _) (entry_bound hp hφ x).1.le
    have hder : ‖D j (V i) x‖ ≤ tr φ x * (A+B) := by
      change ‖D j (D i T ∘ p) x‖ ≤ _
      rw [chain_rule P hφ x ((hD i (p x) hx).differentiableAt (by simp)),mul_add]
      exact (norm_add_le _ _).trans (add_le_add (h' A 0 (hA _ hx)) (h' B 1 (hB _ hx)))
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul hder (hM _ hx) (norm_nonneg _) ((norm_nonneg _).trans hder)
  obtain ⟨C,hC⟩ := prod 0
  obtain ⟨D',hD'⟩ := prod 1
  have cf := (flux_smooth (mix_smooth hφ h₀ t 0) hv i).continuous
  refine ((path_tr_mass P hφ hp h₀).mul_const (C+D')).mono'
    cf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [flux,norm_mul,Real.norm_of_nonneg (density_pos _ _).le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_pos _ _).le
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hC _) (hD' _))

/-- No extra boundedness hypothesis for a smooth compact-coordinate test. -/
theorem compact_gap (P : AtTime K φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (hT : ∀ q ∈ K, ContDiffAt ℝ ∞ T q)
    (eigen : ∀ x, ((hm φ x)⁻¹ * hm (T ∘ p) x).trace + 3*t*T (p x) = 0) :
    T ∘ p = 0 := by
  let k := T ∘ p
  let w := mix φ φ₀ t 0
  let V := lift T p
  obtain ⟨hk,hv⟩ := smooth_lift P hφ hT
  have hw := mix_smooth hφ h₀ t 0
  have he := transported P hφ hT
  have hl : weighted w V = fun x => (-3*t) * k x := by
    unfold V
    rw [← field_eq P hφ hp hT, weighted_eq_lap hφ hp hk hw (path_det P hφ)]
    funext x
    rw [lap_eq_trace hφ hk x]
    unfold k
    rw [Function.comp_apply]
    linarith [eigen x]
  let F := flux w V
  have ht' : 0 < 3*(1-t) := mul_pos (by norm_num) (sub_pos.mpr P.time.2)
  have pos (x : Plane) (hx : val V x ≠ 0) : 0 < div F x := by
    rw [eigen_div hφ h₀ hk hv he t 0 hl]
    exact mul_pos (density_pos _ _) (add_pos_of_nonneg_of_pos
      (trace_nonneg hφ hp hk hv he x) (mul_pos ht' (hp₀ x _ hx)))
  have nn (x : Plane) : 0 ≤ div F x := by
    by_cases hx : val V x = 0
    · rw [eigen_div hφ h₀ hk hv he t 0 hl,hx]
      apply mul_nonneg (density_pos _ _).le
      simpa [Q] using trace_nonneg hφ hp hk hv he x
    exact (pos x hx).le
  have nz := no_source (flux_smooth hw hv) (lift_flux_int P hφ hp h₀ hT) nn
  have hV (x) : val V x = 0 := by
    by_contra hn
    exact (pos x hn).ne' (nz x)
  have ev : V = 0 := funext fun i => funext fun x => congrFun (hV x) i
  rw [ev] at hl
  funext x
  have hx := (congrFun hl x).symm
  have h : (-3*t) * k x = 0 := by simpa [weighted,div,D] using hx
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ht.ne')

end PolarVolumes.Gap
end
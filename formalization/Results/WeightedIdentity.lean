import Results.WeightedPath

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set
open scoped ContDiff

variable {V : VF} {φ φ₀ w k : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}

/-- Fatou and expanding smooth cutoffs prove integrability of the unknown
nonnegative term. This avoids assuming control of the Hessian at infinity. -/
lemma balance {A B : Plane → ℝ} {F : VF} (hf : Smooth F) (hi : ∀ i, Integrable (F i))
    (hb : Continuous B) (ib : Integrable B) (hn : ∀ x, 0 ≤ A x)
    (he : ∀ x, div F x = A x - B x) :
    Integrable A ∧ (∫ x, A x) = ∫ x, B x := by
  obtain ⟨C⟩ := cut_exists
  have ha : Continuous A := by
    have e : A = fun x => div F x + B x := funext fun x => by rw [he,sub_add_cancel]
    rw [e]
    exact (Cut.div_cont hf).add hb
  let T : ℝ → Plane → ℝ := fun r x => C.test r x * A x
  have it {g : Plane → ℝ} (cg : Continuous g) {r : ℝ} (hr : 0 < r) :
      Integrable (fun x => C.test r x * g x) :=
    ((C.smooth_test r).continuous.mul cg).integrable_of_hasCompactSupport
      (C.support_test hr).mul_right
  have t : Tendsto (fun r => ∫ x, T r x) (𝓝[>] 0) (𝓝 (∫ x, B x)) := by
    have h := (C.div_zero hf hi).add (C.integrate ib)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← integral_add (it (Cut.div_cont hf) hr) (it hb hr)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change C.test r x * div F x + C.test r x * B x = _
      rw [he,← mul_add,sub_add_cancel])
  have t' : Tendsto (fun r => ∫⁻ x, ENNReal.ofReal (T r x)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ x, B x))) := by
    apply (ENNReal.tendsto_ofReal t).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ofReal_integral_eq_lintegral_ofReal (it ha hr)
      (Eventually.of_forall fun x => mul_nonneg (C.bound _).1 (hn x))
  have lim (x : Plane) : Tendsto (fun r => ENNReal.ofReal (T r x)) (𝓝[>] 0)
      (𝓝 ‖A x‖ₑ) := by
    rw [Real.eNorm_of_nonneg (hn x)]
    apply ENNReal.tendsto_ofReal
    have a : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 (0:Plane)) := by
      simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul_const x)
    have hu := C.smooth.continuous.continuousAt.tendsto.comp a
    rw [C.one] at hu
    simpa [T,Cut.test,Function.comp_def] using hu.mul_const (A x)
  have ia : Integrable A := by
    refine ⟨ha.aestronglyMeasurable,?_⟩
    have e := lintegral_liminf_le (μ:=volume) (u:=𝓝[>] (0:ℝ))
      (f:=fun r x => ENNReal.ofReal (T r x))
      (fun r => ((C.smooth_test r).continuous.mul ha).measurable.ennreal_ofReal)
    rw [t'.liminf_eq] at e
    simp_rw [(lim _).liminf_eq] at e
    exact lt_of_le_of_lt e ENNReal.ofReal_lt_top
  exact ⟨ia,tendsto_nhds_unique (C.integrate ia) t⟩

def lhs (w : Plane → ℝ) (V : VF) (x : Plane) := density w x * (weighted w V x)^2
def rhs (w : Plane → ℝ) (V : VF) (x : Plane) :=
  density w x * (squareTrace V x + 3 * Q w x (val V x))

lemma bochner (hw : ContDiff ℝ ∞ w) (hv : Smooth V)
    (hi : Integrable (density w)) (hb : Bounded V)
    (ht : ∃ C : ℝ, ∀ x, ‖weighted w V x‖ ≤ C)
    (hn : ∀ x, 0 ≤ squareTrace V x) (hp : Positive w) :
    Integrable (lhs w V) ∧ Integrable (rhs w V) ∧ (∫ x, lhs w V x) = ∫ x, rhs w V x := by
  have hc := (density_smooth hw).continuous
  have hd := (weighted_smooth hw hv).continuous
  have cb : Continuous (lhs w V) := hc.mul (hd.pow 2)
  obtain ⟨C,hC⟩ := ht
  have ib : Integrable (lhs w V) := by
    refine (hi.mul_const (C^2)).mono' cb.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [lhs,norm_mul,norm_pow,Real.norm_of_nonneg (density_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (density_pos _ _).le
  have it (i : I) : Integrable (total w V i) := by
    apply (flux_integrable hw hv hi hb i).sub
    obtain ⟨M,hM⟩ := hb
    have cu : Continuous (correction w V i) := hc.mul (hd.mul (hv i).continuous)
    refine (hi.mul_const (C*M)).mono' cu.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [correction,norm_mul,norm_mul,Real.norm_of_nonneg (density_pos _ _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC x) (hM i x).1 (norm_nonneg _)
      ((norm_nonneg _).trans (hC x))) (density_pos _ _).le
  have ha (x : Plane) : 0 ≤ rhs w V x := by
    have hq : 0 ≤ Q w x (val V x) := by
      by_cases hv' : val V x = 0
      · simp [hv',Q]
      exact (hp _ _ hv').le
    exact mul_nonneg (density_pos _ _).le (add_nonneg (hn _) (mul_nonneg (by norm_num) hq))
  have he (x : Plane) : div (total w V) x = rhs w V x - lhs w V x := by
    rw [bochner_div hw hv,mul_sub]
    rfl
  have h := balance (total_smooth hw hv) it cb ib ha he
  exact ⟨ib,h.1,h.2.symm⟩

lemma mix_pos (hφ : ContDiff ℝ ∞ φ) (pφ : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀)
    (p₀ : Positive φ₀) (ht : t ∈ Ico (0:ℝ) 1) (c : ℝ) :
    Positive (mix φ φ₀ t c) := by
  intro x v hv
  have he : Q (mix φ φ₀ t c) x v = t * Q φ x v + (1-t) * Q φ₀ x v := by
    simp only [Q,Fin.sum_univ_two,mix_H hφ h₀]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht.1 (pφ x v hv).le)
    (mul_pos (sub_pos.mpr ht.2) (p₀ x v hv))

lemma weighted_bound (hb : Bounded V)
    (hd : ∃ C : ℝ, ∀ i x, ‖D i w x‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖weighted w V x‖ ≤ C := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨C,hC⟩ := hd
  refine ⟨M+M+‖(3:ℝ)‖*(C*M+C*M),fun x => ?_⟩
  have hm (i : I) : ‖D i w x * V i x‖ ≤ C*M := by
    rw [norm_mul]
    exact mul_le_mul (hC i x) (hM i x).1 (norm_nonneg _) ((norm_nonneg _).trans (hC i x))
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (norm_add_le _ _).trans (add_le_add ((hM _ _).2 _) ((hM _ _).2 _))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hm 0) (hm 1)))
      (norm_nonneg _)

open Transverse Sublevel

lemma path_weight_bound (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : ContDiff ℝ ∞ φ₀) :
    ∃ C : ℝ, ∀ i x, ‖D i (mix φ φ₀ t 0) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := P.compact.exists_bound_of_continuousOn (f:=fun x => x) continuousOn_id
  refine ⟨‖t‖*C + ‖1-t‖*C,fun i x => ?_⟩
  simp only [mix_D hφ h₀,directional_D hφ P.grad,directional_D h₀ P.grad₀]
  have h (q : Plane → Plane) (hq : range q = interior K) : ‖q x i‖ ≤ C :=
    (norm_le_pi_norm (q x) i).trans (hC _ (interior_subset (hq ▸ mem_range_self x)))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ P.image) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h _ P.image₀) (norm_nonneg _))

/-- The integrated spectral identity on path II, with integrability of both
sides deduced by cutoffs and Fatou. -/
theorem path_identity (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (pφ : Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (h₀p : Positive φ₀)
    (hk : ContDiff ℝ ∞ k) (hb : Bounded (gradField φ k)) :
    let w := path φ φ₀ t
    let V := gradField φ k
    let L := fun x => density w x * ((hm φ x)⁻¹ * hm k x).trace ^ 2
    let R := fun x => density w x * (squareTrace V x + 3 * Q w x (val V x))
    Integrable L ∧ Integrable R ∧ (∫ x, L x) = ∫ x, R x := by
  have hw := mix_smooth hφ h₀ t 0
  have h := bochner hw (field_smooth hφ pφ hk) (field_mass P) hb
    (weighted_bound hb (path_weight_bound P hφ h₀))
    (trace_nonneg hφ pφ hk (field_smooth hφ pφ hk) (field_action hφ pφ k))
    (mix_pos hφ pφ h₀ h₀p P.time 0)
  have he := weighted_eq_lap hφ pφ hk hw (path_det P hφ)
  unfold lhs rhs at h
  simp only [he,lap_eq_trace hφ hk] at h
  rw [mix_path] at h
  exact h

/-- Quantitative exponential decay, obtained from the support growth of both potentials. -/
theorem path_tail (P : AtTime K φ φ₀ p p₀ t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x, density (path φ φ₀ t) x ≤ C * Real.exp (-δ * ‖x‖) := by
  let w := path φ φ₀ t
  have hw := path_growth P.growth P.growth₀ ⟨P.time.1,P.time.2.le⟩
  obtain ⟨δ,hδ,B,_,hb⟩ := reference_growth hw P.inside
  refine ⟨3*δ,mul_pos (by norm_num) hδ,9*Real.exp (3*(B-w 0)),mul_pos (by norm_num)
    (Real.exp_pos _),fun x => ?_⟩
  rw [density,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  unfold w
  linarith [hb x]

end PolarVolumes.Gap
end
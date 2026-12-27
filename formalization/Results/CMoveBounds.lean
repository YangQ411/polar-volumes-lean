import Results.CSpaceSeven
import Results.HomogeneousBridge
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set Z} {B : ℝ}

lemma axis_bound (L : Z →L[ℝ] E) (hb : 0 ≤ B)
    (h : ∀ i, ‖L (axis i)‖ ≤ B) : ‖L‖ ≤ 4 * B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  calc
    ‖L x‖ = ‖∑ i : Idx, realVec x i • L (axis i)‖ := by
      rw [show L x = _ from congrArg L (decompose x),map_sum]
      simp only [map_smul]
    _ ≤ ∑ i : Idx, ‖realVec x i • L (axis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Idx, ‖x‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hr : ‖realVec x i‖ ≤ ‖x‖ := by
        apply le_trans _ (norm_le_pi_norm x i.1)
        rw [Real.norm_eq_abs,realVec]
        split
        · exact Complex.abs_re_le_norm _
        · exact Complex.abs_im_le_norm _
      exact mul_le_mul hr (h i) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * B * ‖x‖ := by
      simp [Idx]
      ring

lemma smooth_word {f : Z → E} (hf : ContDiff ℝ ∞ f) (l : List Idx) :
    ContDiff ℝ ∞ (mixed l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

lemma mixed_df {f : Z → E} (hf : ContDiff ℝ ∞ f) (i : Idx) (l : List Idx) :
    (fun z => mixed l (fderiv ℝ f) z (axis i)) = mixed (l ++ [i]) f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hd := smooth_word (hf.fderiv_right (m:=∞) (by simp)) l
    funext z
    rw [List.cons_append,mixed,mixed,← ih]
    dsimp only
    rw [fderiv_clm_apply (hd.differentiable (by simp) z) (differentiableAt_const (axis i))]
    simp

theorem mixed_bound (n : ℕ) {f : Z → E} (hf : ContDiff ℝ ∞ f) (hb : 0 ≤ B)
    {z : Z} (hm : ∀ l : List Idx, l.length = n → ‖mixed l f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ n f z‖ ≤ 4^n * B := by
  induction n generalizing E B with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact hm [] rfl
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,pow_succ,mul_assoc]
    apply ih (hf.fderiv_right (m:=∞) (by simp)) (by positivity)
    intro l hl
    apply axis_bound _ hb
    intro i
    have hh := congrFun (mixed_df hf i l) z
    exact hh.symm ▸ hm (l ++ [i]) (by simp [hl])

def boundedLip (O : Set Z) (f : Z → E) (B : ℝ) :=
  (∀ x ∈ O, ‖f x‖ ≤ B) ∧ ∀ x ∈ O, ∀ y ∈ O, ‖f x - f y‖ ≤ B * dist x y

lemma boundedLip_of (hc : Convex ℝ O) {f : Z → E} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ z ∈ O, ‖f z‖ ≤ B) (h1 : ∀ z ∈ O, ‖fderiv ℝ f z‖ ≤ B) : boundedLip O f B := by
  refine ⟨h0,?_⟩
  intro x hx y hy
  rw [dist_eq_norm]
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) h1 hy hx

lemma boundedLip_iter (hc : Convex ℝ O) {f : Z → E} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, n ≤ 1 → ∀ z ∈ O, ‖iteratedFDeriv ℝ n f z‖ ≤ B) : boundedLip O f B := by
  apply boundedLip_of hc hf
  · simpa using h 0 (by decide)
  simpa using h 1 (by decide)

theorem mixed_control {f : Z → ℝ} (hc : Convex ℝ O) (hf : ContDiff ℝ ∞ f)
    (hb : 0 ≤ B) (hm : ∀ l : List Idx, l.length ≤ 3 → ∀ z ∈ O, ‖mixed l f z‖ ≤ B) :
    (∀ n : ℕ, n ≤ 3 → ∀ z ∈ O, ‖iteratedFDeriv ℝ n f z‖ ≤ 64*B) ∧
    boundedLip O f (64*B) ∧ boundedLip O (fderiv ℝ f) (64*B) ∧
    boundedLip O (fderiv ℝ (fderiv ℝ f)) (64*B) := by
  have h (n : ℕ) (hn : n ≤ 3) (z : Z) (hz : z ∈ O) :
      ‖iteratedFDeriv ℝ n f z‖ ≤ 64*B := by
    apply (mixed_bound n hf hb (fun l hl => hm l (hl.trans_le hn) z hz)).trans
    apply mul_le_mul_of_nonneg_right _ hb
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn).trans (by norm_num)
  have hd := hf.fderiv_right (m:=∞) (by simp)
  refine ⟨h,boundedLip_iter hc hf (fun n hn => h n (by omega)),
    boundedLip_iter hc hd ?_,boundedLip_iter hc (hd.fderiv_right (m:=∞) (by simp)) ?_⟩
  · intro n hn z hz
    rw [norm_iteratedFDeriv_fderiv]
    exact h _ (by omega) z hz
  intro n hn z hz
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  exact h _ (by omega) z hz

#print axioms mixed_control

end PolarVolumes.LocalLift.Sobolev.Dirichlet

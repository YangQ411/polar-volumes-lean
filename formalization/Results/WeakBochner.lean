import Results.TraceComparison
import Results.GraphInverse

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

theorem change_mass (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (g : Plane → ℝ) :
    let j := density (mix φ φ₀ t 0)
    (Integrable g (volume.restrict K) ↔ Integrable (fun s => j s * g (p s))) ∧
    (∫ q in K, g q) = ∫ s, j s * g (p s) := by
  have e : volume.restrict (interior K) = volume.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (P.convex.addHaar_frontier volume)⟩
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (P.smooth x).hasFDerivAt.hasFDerivWithinAt) P.injective.injOn g
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (P.smooth x).hasFDerivAt.hasFDerivWithinAt) P.injective.injOn g
  have ab (x : Plane) : |(fderiv ℝ p x).det| = density (mix φ φ₀ t 0) x := by
    rw [← path_det P hφ,det_grad hφ P.grad P.smooth]
    exact abs_of_pos ((det_grad hφ P.grad P.smooth x) ▸ (positive_det hφ hp x).2)
  simp only [image_univ,P.image,IntegrableOn,e,Measure.restrict_univ,smul_eq_mul,ab] at h₁ h₂
  exact ⟨h₁,h₂⟩

def penalty (φ φ₀ : Plane → ℝ) (p : Plane → Plane) (t : ℝ) (y : Plane) :=
  3*(1-t) / lap φ₀ φ (Function.invFun p y)

theorem penalty_pos (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀)
    (hp₀ : Positive φ₀) (y : Plane) : 0 < penalty φ φ₀ p t y :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr P.time.2)) (Trace.lap_pos h₀ hp₀ hφ hp _)

theorem remainder_bound (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀)
    (hp₀ : Positive φ₀) (s d : Plane) :
    penalty φ φ₀ p t (p s) * Q φ s d + 3*t * Q φ s d ≤
      3 * Q (mix φ φ₀ t 0) s d := by
  have he : Q (mix φ φ₀ t 0) s d = t * Q φ s d + (1-t) * Q φ₀ s d := by
    simp only [Q,Fin.sum_univ_two,mix_H hφ h₀]
    ring
  have hu := Trace.compare h₀ hp₀ hφ hp s d
  have hl := Trace.lap_pos h₀ hp₀ hφ hp s
  rw [he,penalty,Function.leftInverse_invFun P.injective s,div_mul_eq_mul_div]
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mpr
    (hu.trans_eq (mul_comm _ _))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (sub_nonneg.mpr P.time.2.le))
  rw [← mul_div_assoc] at hm
  linarith

theorem lifted_balance (P : AtTime K φ φ₀ p p₀ t)
    (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀)
    (hp₀ : Positive φ₀) {T : Plane → ℝ} (hT : ContDiff ℝ ∞ T)
    (hi : Integrable (lhs (mix φ φ₀ t 0) (lift T p))) :
    Integrable (rhs (mix φ φ₀ t 0) (lift T p)) ∧
    (∫ s, rhs (mix φ φ₀ t 0) (lift T p) s) =
      ∫ s, lhs (mix φ φ₀ t 0) (lift T p) s := by
  let w := mix φ φ₀ t 0
  let V := lift T p
  have hw := mix_smooth hφ h₀ t 0
  have hs : ∀ q ∈ K, ContDiffAt ℝ ∞ T q := fun _ _ => hT.contDiffAt
  obtain ⟨hk,hv⟩ := smooth_lift P hφ hs
  have hc := (density_smooth hw).continuous
  have hd := (weighted_smooth hw hv).continuous
  have it (i : I) : Integrable (total w V i) := by
    apply (lift_flux_int P hφ hp h₀ hs i).sub
    obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn (f := D i T)
      (D_inf hT i).continuous.continuousOn
    have cu : Continuous (correction w V i) := hc.mul (hd.mul (hv i).continuous)
    refine (hi.add ((field_mass P).mul_const (M^2))).mono'
      cu.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hm : ‖V i x‖ ≤ M := hM _ (interior_subset (P.image ▸ mem_range_self x))
    change ‖correction w V i x‖ ≤ lhs w V x + density w x * M^2
    rw [correction,lhs,norm_mul,Real.norm_of_nonneg (density_pos _ _).le,
      norm_mul, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (density_pos _ _).le
    apply (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|weighted w V x| - M),sq_abs (weighted w V x),sq_nonneg M]
  have cb : Continuous (lhs w V) := hc.mul (hd.pow 2)
  have ha (x : Plane) : 0 ≤ rhs w V x := mul_nonneg (density_pos _ _).le
    (add_nonneg (trace_nonneg hφ hp hk hv (transported P hφ hs) x)
      (mul_nonneg (by norm_num) (Trace.Q_nn (mix_pos hφ hp h₀ hp₀ P.time 0) _ _)))
  refine balance (total_smooth hw hv) it cb hi ha ?_
  intro x
  rw [bochner_div hw hv,mul_sub]
  rfl

end PolarVolumes.Gap

import Results.WeakExclusionInverse
import Results.ReferenceMean
noncomputable section
namespace PolarVolumes.Transverse.Compactness
open Area MeasureTheory Set Filter Oscillation
open scoped Topology ContDiff

variable {K : Set Plane} {x q : Plane} {a : ℝ} {G f : Plane → ℝ}

lemma scale_energy_at (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    {b : ℝ} (hb : 0 < b) (ha : b ≤ a) (ha' : a ≤ 1) (hg : Continuous G) (hn : ∀ z, 0 ≤ G z) :
    (∫ y in K, G (contract q a y)) ≤ (b^2)⁻¹ * ∫ y in K, G y := by
  have hpos : 0 < a := by linarith
  have hs : contract q a '' K ⊆ K := (closed h hq hpos.le ha').image_subset
  have e := integral_image_eq_integral_abs_det_fderiv_smul
    (f := contract q a) (f' := fun _ => a • ContinuousLinearMap.id ℝ Plane)
    volume hk.measurableSet (fun x _ => (Oscillation.diff q a x).hasFDerivWithinAt)
      (injection q hpos).injOn G
  simp only [jac,abs_of_nonneg (sq_nonneg a),smul_eq_mul,integral_const_mul] at e
  have he : (∫ y in contract q a '' K, G y) ≤ ∫ y in K, G y :=
    setIntegral_mono_set (hg.continuousOn.integrableOn_compact hk)
      (Eventually.of_forall hn) (Eventually.of_forall fun _ hy => hs hy)
  rw [e] at he
  have hh : b^2 ≤ a^2 := by nlinarith
  have hz : 0 ≤ ∫ y in K, G (contract q a y) := integral_nonneg fun _ => hn _
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < b^2),mul_comm]
  exact (mul_le_mul_of_nonneg_right hh hz).trans he


theorem long_contraction (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (ha : 0 < a) (ha' : a < 1) (hf : ContDiff ℝ 1 f)
    (hg : Continuous G) (hn : ∀ z, 0 ≤ G z)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) a, t^2 * ‖fderiv ℝ f (path x q t)‖^2 ≤ C * G (path x q t)) :
    (∫ x in K, (f (path x q a) - f x)^2) ≤
      4 * ( (1-a^2)^2 )⁻¹ * a^2 * Metric.diam K^2 * C * ∫ y in K, G y := by
  let D := 4 * Metric.diam K^2 * C
  have hd : 0 ≤ D := by unfold D; positivity
  let b := fun (x : Plane) (t : ℝ) => G (path x q t)
  have bc : Continuous (Function.uncurry b) := by
    unfold Function.uncurry b path
    fun_prop
  have hi : Integrable (Function.uncurry b) ((volume.restrict K).prod (volume.restrict (Icc 0 a))) := by
    rw [Measure.prod_restrict]
    exact bc.continuousOn.integrableOn_compact (hk.prod isCompact_Icc)
  have ht : (∫ x in K, ∫ t in Icc 0 a, b x t) ≤ a * (((1-a^2)^2)⁻¹ * ∫ y in K, G y) := by
    rw [integral_integral_swap hi]
    have he : ∀ z : ℝ, (∫ _ in Icc 0 a, z) = a*z := fun z => by
      simp [setIntegral_const,measureReal_def,Real.volume_Icc,ha.le]
    rw [← he]
    refine setIntegral_mono_on hi.integral_prod_right (integrableOn_const isCompact_Icc.measure_ne_top)
      measurableSet_Icc fun t ht => ?_
    simp only [b,path_eq]
    exact scale_energy_at h hk hq (by nlinarith) (by nlinarith [ht.1,ht.2]) (by nlinarith) hg hn
  calc
    _ ≤ ∫ x in K, a * (D * ∫ t in Icc 0 a, b x t) := by
      have hf' := hf.continuous
      have hu : Continuous (fun x => (f (path x q a)-f x)^2) := by unfold path; fun_prop
      refine setIntegral_mono_on (hu.continuousOn.integrableOn_compact hk)
        ((hi.integral_prod_left.const_mul D).const_mul a) hk.measurableSet fun x hx => ?_
      apply (increment_square hf x q ha).trans
      apply mul_le_mul_of_nonneg_left _ ha.le
      rw [← integral_const_mul]
      have h1 : Continuous (speed f x q) :=
        ((hf.continuous_fderiv (by simp)).comp (smooth_path x q)).clm_apply
          (by fun_prop : Continuous (fun t : ℝ => (2*t) • (q-x)))
      have h2 : Continuous (fun t => D * b x t) := continuous_const.mul (hg.comp (smooth_path x q))
      exact setIntegral_mono_on ((h1.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        (h2.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
        (fun t ht => speed_bound hk hx hq (hb x hx t ht))
    _ ≤ _ := by
      simp only [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hd) ha.le).trans
      unfold D
      exact le_of_eq (by ring)

#print axioms long_contraction
end PolarVolumes.Transverse.Compactness

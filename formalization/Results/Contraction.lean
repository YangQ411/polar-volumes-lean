import Results.Oscillation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace PolarVolumes.Transverse.Compactness
open Area MeasureTheory Set Filter Oscillation
open scoped Topology ContDiff

variable {K : Set Plane} {x q : Plane} {a : ℝ} {G f : Plane → ℝ}

lemma mean_square {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u : X → ℝ} (hi : Integrable u μ) (hi' : Integrable (fun x => (u x)^2) μ)
    (hm : 0 < μ.real univ) :
    (∫ x, u x ∂μ)^2 ≤ μ.real univ * ∫ x, (u x)^2 ∂μ := by
  let z := (∫ x, u x ∂μ) / μ.real univ
  have h := integral_nonneg (μ:=μ) (fun x => sq_nonneg (u x-z))
  simp_rw [sub_sq] at h
  have h2 : Integrable (fun x => 2 * u x * z) μ := (hi.const_mul 2).mul_const z
  have h3 : Integrable (fun x => u x ^ 2 - 2 * u x * z) μ := hi'.sub h2
  rw [integral_add h3 (integrable_const _),
      integral_sub hi' h2,integral_mul_const,integral_const_mul,
      integral_const,smul_eq_mul] at h
  dsimp [z] at h
  field_simp at h
  linarith

def path (x q : Plane) (t : ℝ) := x + t^2 • (q-x)
lemma path_eq (x q : Plane) (t : ℝ) : path x q t = contract q (1-t^2) x := by
  unfold path contract
  module

lemma mem_path (h : Convex ℝ K) (hx : x ∈ K) (hq : q ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    path x q t ∈ K := by
  rw [path_eq]
  exact closed h hq (by nlinarith [ht.1,ht.2]) (by nlinarith) hx

def speed (f : Plane → ℝ) (x q : Plane) (t : ℝ) :=
  fderiv ℝ f (path x q t) ((2*t) • (q-x))

lemma smooth_path (x q : Plane) : Continuous (path x q) := by unfold path; fun_prop

lemma tangent (hf : ContDiff ℝ 1 f) (x q : Plane) (t : ℝ) :
    HasDerivAt (fun u => f (path x q u)) (speed f x q t) t := by
  apply ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t)
  unfold path
  simpa using (((hasDerivAt_id' t).pow 2).smul_const (q-x)).const_add x

lemma increment_square (hf : ContDiff ℝ 1 f) (x q : Plane) (ha : 0 < a) :
    (f (path x q a)-f x)^2 ≤ a * ∫ t in Icc 0 a, speed f x q t ^ 2 := by
  have h : Continuous (speed f x q) := by
    have H := (hf.continuous_fderiv (by simp)).comp (smooth_path x q)
    exact H.clm_apply (by fun_prop : Continuous (fun t : ℝ => (2*t) • (q-x)))
  let μ := volume.restrict (Icc 0 a)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hm : μ.real univ = a := by simp [μ,measureReal_def,Real.volume_Icc,ha.le]
  have h1 := mean_square μ (h.continuousOn.integrableOn_compact isCompact_Icc)
    ((h.pow 2).continuousOn.integrableOn_compact isCompact_Icc) (hm ▸ ha)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => f (path x q t))
    (a:=0) (b:=a) (fun t _ => tangent hf x q t) (h.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ha.le,← integral_Icc_eq_integral_Ioc] at he
  rw [show path x q 0 = x by simp [path]] at he
  rw [← he]
  rw [hm] at h1
  exact h1


lemma scale_energy (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hg : Continuous G) (hn : ∀ z, 0 ≤ G z) :
    (∫ y in K, G (contract q a y)) ≤ 4 * ∫ y in K, G y := by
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
  have hh : (1:ℝ)/4 ≤ a^2 := by nlinarith
  have hz : 0 ≤ ∫ y in K, G (contract q a y) := integral_nonneg fun _ => hn _
  linarith [mul_le_mul_of_nonneg_right hh hz]


lemma speed_bound (hK : IsCompact K) (hx : x ∈ K) (hq : q ∈ K)
    {C t : ℝ} (hb : t^2 * ‖fderiv ℝ f (path x q t)‖^2 ≤ C * G (path x q t)) :
    speed f x q t ^ 2 ≤ 4 * Metric.diam K ^ 2 * C * G (path x q t) := by
  have h := (fderiv ℝ f (path x q t)).le_opNorm ((2*t) • (q-x))
  rw [norm_smul] at h
  have hz : ‖q-x‖ ≤ Metric.diam K := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hK.isBounded hq hx
  calc
    _ = ‖speed f x q t‖ ^ 2 := by simp
    _ ≤ (‖fderiv ℝ f (path x q t)‖ * (‖2*t‖ * Metric.diam K)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (by gcongr)) _
    _ = 4 * Metric.diam K^2 * (t^2 * ‖fderiv ℝ f (path x q t)‖^2) := by
      rw [Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]; ring
    _ ≤ _ := by rw [mul_assoc (4 * Metric.diam K ^ 2) C]; gcongr

theorem contraction (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (ha : 0 < a) (ha' : a ≤ 1/2) (hf : ContDiff ℝ 1 f)
    (hg : Continuous G) (hn : ∀ z, 0 ≤ G z)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) a, t^2 * ‖fderiv ℝ f (path x q t)‖^2 ≤ C * G (path x q t)) :
    (∫ x in K, (f (path x q a) - f x)^2) ≤
      16 * a^2 * Metric.diam K^2 * C * ∫ y in K, G y := by
  let D := 4 * Metric.diam K^2 * C
  have hd : 0 ≤ D := by unfold D; positivity
  let b := fun (x : Plane) (t : ℝ) => G (path x q t)
  have bc : Continuous (Function.uncurry b) := by
    unfold Function.uncurry b path
    fun_prop
  have hi : Integrable (Function.uncurry b) ((volume.restrict K).prod (volume.restrict (Icc 0 a))) := by
    rw [Measure.prod_restrict]
    exact bc.continuousOn.integrableOn_compact (hk.prod isCompact_Icc)
  have ht : (∫ x in K, ∫ t in Icc 0 a, b x t) ≤ a * (4 * ∫ y in K, G y) := by
    rw [integral_integral_swap hi]
    have he : ∀ z : ℝ, (∫ _ in Icc 0 a, z) = a*z := fun z => by
      simp [setIntegral_const,measureReal_def,Real.volume_Icc,ha.le]
    rw [← he]
    refine setIntegral_mono_on hi.integral_prod_right (integrableOn_const isCompact_Icc.measure_ne_top)
      measurableSet_Icc fun t ht => ?_
    simp only [b,path_eq]
    exact scale_energy h hk hq (by nlinarith [ht.1,ht.2]) (by nlinarith) hg hn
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

#print axioms contraction
end PolarVolumes.Transverse.Compactness

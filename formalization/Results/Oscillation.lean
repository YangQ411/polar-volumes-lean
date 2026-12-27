import Results.CompactCriterion

noncomputable section
namespace PolarVolumes.Transverse.Oscillation
open Area Set MeasureTheory Filter Topology
variable {K : Set Plane} {q : Plane} {t : ℝ} {u : Plane → ℝ} {g : Plane → Plane}

def contract (q : Plane) (t : ℝ) (y : Plane) := t • y + (1-t) • q

lemma closed (h : Convex ℝ K) (hq : q ∈ K) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    MapsTo (contract q t) K K := by
  intro y hy
  exact h hy hq ht (sub_nonneg.mpr h1) (by ring)

lemma inside (h : Convex ℝ K) (hq : q ∈ K) (ht : 0 < t) (h1 : t ≤ 1) :
    MapsTo (contract q t) (interior K) (interior K) := by
  intro y hy
  exact h.combo_interior_self_mem_interior hy hq ht (sub_nonneg.mpr h1) (by ring)

lemma diff (q : Plane) (t : ℝ) (x : Plane) :
    HasFDerivAt (contract q t) (t • ContinuousLinearMap.id ℝ Plane) x := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) (x := x)).const_smul t).add_const _

lemma jac (t : ℝ) :
    (t • ContinuousLinearMap.id ℝ Plane).det = t^2 := by
  change LinearMap.det (t • (LinearMap.id : Plane →ₗ[ℝ] Plane)) = _
  rw [LinearMap.det_smul,LinearMap.det_id]
  simp [Plane]

lemma injection (q : Plane) (ht : 0 < t) : Function.Injective (contract q t) := by
  intro a b h
  unfold contract at h
  have e : t • a = t • b := add_right_cancel h
  simpa [inv_smul_smul₀ ht.ne'] using congrArg (fun v : Plane => t⁻¹ • v) e

def acc (g : Plane → Plane) (q : Plane) (t : ℝ) (y : Plane) :=
  t^2 * ‖g (contract q t y)‖^3

lemma scale (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (ht : 0 < t) (h₁ : t ≤ 1) (hg : IntegrableOn (fun y => ‖g y‖^3) K volume) :
    IntegrableOn (acc g q t) K volume ∧
      (∫ y in K, acc g q t y) ≤ ∫ y in K, ‖g y‖^3 := by
  have hn : contract q t '' K ⊆ K := (closed h hq ht.le h₁).image_subset
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (f := contract q t) (f' := fun _ => t • ContinuousLinearMap.id ℝ Plane)
    volume hk.measurableSet (fun x _ => (diff q t x).hasFDerivWithinAt)
      (injection q ht).injOn (fun y => ‖g y‖^3)
  have he := integral_image_eq_integral_abs_det_fderiv_smul
    (f := contract q t) (f' := fun _ => t • ContinuousLinearMap.id ℝ Plane)
    volume hk.measurableSet (fun x _ => (diff q t x).hasFDerivWithinAt)
      (injection q ht).injOn (fun y => ‖g y‖^3)
  simp only [jac,abs_of_nonneg (sq_nonneg t),smul_eq_mul] at hi he
  refine ⟨hi.mp (hg.mono_set hn),?_⟩
  unfold acc
  rw [← he]
  exact setIntegral_mono_set hg (Eventually.of_forall fun y => by exact pow_nonneg (norm_nonneg _) _) (Eventually.of_forall fun _ hy => hn hy)

lemma ae_inside (h : Convex ℝ K) : ∀ᵐ y ∂volume.restrict K, y ∈ interior K := by
  have e : volume.restrict (interior K) = volume.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (h.addHaar_frontier volume)⟩
  rw [← e]
  exact ae_restrict_mem isOpen_interior.measurableSet

def Supporting (K : Set Plane) (u : Plane → ℝ) (g : Plane → Plane) :=
  ∀ x ∈ interior K, ∀ y ∈ K, u x + dot (g x) (y-x) ≤ u y

lemma pair_bound (a b : Plane) : |dot a b| ≤ 2 * ‖a‖ * ‖b‖ := by
  have h (i : Fin 2) : |a i * b i| ≤ ‖a‖ * ‖b‖ := by
    rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (norm_nonneg _) (norm_nonneg _)
  exact (abs_add_le _ _).trans (by linarith [h 0,h 1])

lemma young (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    3 * L^2 * a ≤ 2*L^3 + a^3 := by
  nlinarith [mul_nonneg (sq_nonneg (a-L)) (show 0 ≤ a+2*L by positivity)]

lemma raw (hk : IsCompact K) (hq : q ∈ K) {y : Plane} (hy : y ∈ K)
    {r : ℝ} (ht : 0 ≤ t) (hr : |r-t| ≤ 7*t) :
    ‖contract q r y - contract q t y‖ ≤ 7*t*Metric.diam K := by
  have hd : ‖y-q‖ ≤ Metric.diam K := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hk.isBounded hy hq
  rw [show contract q r y - contract q t y = (r-t) • (y-q) by unfold contract; module,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hr hd (norm_nonneg _) (by positivity)

lemma segment (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (hs : Supporting K u g) {y : Plane} (hy : y ∈ interior K)
    {R r L : ℝ} (hR : 0 < R) (ht : R^3 ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : |r-R^3| ≤ 7*R^3) (hL : 0 ≤ L) :
    3*L^2 * (u (contract q (R^3) y) - u (contract q r y)) ≤
      (14 * Metric.diam K * R) * (2*L^3 + acc g q (R^3) y) := by
  let a := contract q (R^3) y
  let b := contract q r y
  have ha : a ∈ interior K := inside h hq (by positivity) ht hy
  have hb : b ∈ K := closed h hq hr0 hr1 (interior_subset hy)
  have h₁ : u a - u b ≤ |dot (g a) (b-a)| :=
    le_trans (by linarith [hs a ha b hb]) (neg_le_abs _)
  have h₂ : ‖b-a‖ ≤ 7*R^3*Metric.diam K :=
    raw hk hq (interior_subset hy) (by positivity) hr
  have h₃ := (h₁.trans (pair_bound _ _)).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hd : 0 ≤ Metric.diam K := Metric.diam_nonneg
  calc
    _ ≤ 3*L^2 * (2*‖g a‖ * (7*R^3*Metric.diam K)) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = 14 * Metric.diam K * R * (3*L^2 * (R^2 * ‖g a‖)) := by ring
    _ ≤ 14 * Metric.diam K * R * (2*L^3 + (R^2 * ‖g a‖)^3) :=
      mul_le_mul_of_nonneg_left (young _ _ (by positivity) hL) (by positivity)
    _ = _ := by unfold acc a; ring

lemma continuous_contract (h : Convex ℝ K) (hq : q ∈ K) (hu : ContinuousOn u K)
    (ht : 0 ≤ t) (h₁ : t ≤ 1) : ContinuousOn (fun y => u (contract q t y)) K :=
  hu.comp (show Continuous (contract q t) by unfold contract; fun_prop).continuousOn
    (closed h hq ht h₁)

def avg (u : Plane → ℝ) (K : Set Plane) (q : Plane) (t : ℝ) :=
  ∫ y in K, u (contract q t y)

lemma increment (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (hs : Supporting K u g) (hu : ContinuousOn u K)
    (hg : IntegrableOn (fun y => ‖g y‖^3) K volume)
    {L R r : ℝ} (hL : 0 < L) (hm : (∫ y in K, ‖g y‖^3) ≤ volume.real K * L^3)
    (hR : 0 < R) (ht : R^3 ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : |r-R^3| ≤ 7*R^3) :
    avg u K q (R^3) - avg u K q r ≤ (14 * Metric.diam K * L * volume.real K) * R := by
  have h₁ := (continuous_contract h hq hu (by positivity) ht).integrableOn_compact (μ := volume) hk
  have h₂ := (continuous_contract h hq hu hr0 hr1).integrableOn_compact (μ := volume) hk
  obtain ⟨hi,he⟩ := scale h hk hq (by positivity) ht hg
  have hc : Integrable (fun _ : Plane => 2*L^3) (volume.restrict K) :=
    integrableOn_const hk.measure_ne_top
  unfold IntegrableOn at h₁ h₂ hi
  have e := integral_mono_ae ((h₁.sub h₂).const_mul (3*L^2))
    ((hc.add hi).const_mul (14*Metric.diam K*R)) (by
      filter_upwards [ae_inside h] with y hy
      exact segment h hk hq hs hy hR ht hr0 hr1 hr hL.le)
  simp only [Pi.sub_apply,Pi.add_apply,integral_const_mul,integral_sub h₁ h₂,integral_add hc hi,setIntegral_const,
    smul_eq_mul] at e
  have hd : 0 ≤ Metric.diam K := Metric.diam_nonneg
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*L^2)
  refine e.trans ?_
  calc
    _ ≤ 14*Metric.diam K*R * (2 * (volume.real K * L^3) + volume.real K * L^3) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (he.trans hm)) (by positivity)
    _ = _ := by ring

def radius (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma rpos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma rle (n : ℕ) : radius n ^ 3 ≤ 1 :=
  pow_le_one₀ (rpos _).le (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

lemma rsucc (n : ℕ) : radius (n+1) = radius n / 2 := by
  unfold radius
  rw [pow_succ]
  ring

lemma approach (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K) (hu : ContinuousOn u K) :
    Tendsto (fun n => avg u K q (radius n ^ 3)) atTop (𝓝 (volume.real K * u q)) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hu
  let f (n : ℕ) (y : Plane) := u (contract q (radius n^3) y)
  have er : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have er' : Tendsto (fun n => radius n^3) atTop (𝓝 0) := by
    simpa using er.pow 3
  have he := tendsto_integral_of_dominated_convergence (μ := volume.restrict K)
    (F := f) (f := fun _ => u q) (fun _ => B)
    (fun n => ((continuous_contract h hq hu (pow_nonneg (rpos n).le _) (rle n)).integrableOn_compact (μ := volume) hk).aestronglyMeasurable)
    (integrableOn_const hk.measure_ne_top)
    (by
      intro n
      filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
      exact hB _ (closed h hq (pow_nonneg (rpos n).le _) (rle n) hy))
    (by
      filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
      have ht : Tendsto (fun n => contract q (radius n^3) y) atTop (𝓝 q) := by
        simpa [contract] using (er'.smul (tendsto_const_nhds (x := y))).add
          (((tendsto_const_nhds (x := (1:ℝ))).sub er').smul (tendsto_const_nhds (x := q)))
      exact (hu q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,
        (Eventually.of_forall fun n => closed h hq (pow_nonneg (rpos n).le _) (rle n) hy)⟩))
  rw [setIntegral_const,smul_eq_mul] at he
  exact he

lemma upper (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (hs : Supporting K u g) (hu : ContinuousOn u K)
    (hg : IntegrableOn (fun y => ‖g y‖^3) K volume)
    {L : ℝ} (hL : 0 < L) (hm : (∫ y in K, ‖g y‖^3) ≤ volume.real K * L^3) :
    volume.real K * u q ≤ (∫ y in K, u y) + 14 * Metric.diam K * L * volume.real K := by
  let A := 14 * Metric.diam K * L * volume.real K
  have hd : 0 ≤ Metric.diam K := Metric.diam_nonneg
  have ha : 0 ≤ A := by unfold A; positivity
  have step (n : ℕ) :
      avg u K q (radius n ^ 3) ≤ (∫ y in K, u y) + A * (1 - radius n) := by
    induction n with
    | zero =>
      simp [radius,avg,contract]
    | succ n ih =>
      have hr : |radius n ^ 3 - radius (n+1)^3| ≤ 7 * radius (n+1)^3 := by
        rw [show radius n ^ 3 - radius (n+1)^3 = 7 * radius (n+1)^3 by rw [rsucc]; ring]
        exact (abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (rpos _).le _))).le
      have e := increment h hk hq hs hu hg hL hm (rpos _) (rle _)
        (pow_nonneg (rpos _).le _) (rle _) hr
      change _ ≤ A * radius (n+1) at e
      rw [show 1-radius (n+1) = (1-radius n) + radius (n+1) by rw [rsucc]; ring,mul_add]
      linarith
  apply le_of_tendsto (approach h hk hq hu)
  exact Eventually.of_forall fun n => (step n).trans
    (add_le_add le_rfl (mul_le_of_le_one_right ha (sub_le_self _ (rpos n).le)))

lemma lower (h : Convex ℝ K) (hk : IsCompact K) (hq : q ∈ K)
    (hs : Supporting K u g) (hu : ContinuousOn u K)
    (hg : IntegrableOn (fun y => ‖g y‖^3) K volume)
    {L : ℝ} (hL : 0 < L) (hm : (∫ y in K, ‖g y‖^3) ≤ volume.real K * L^3) :
    (∫ y in K, u y) - volume.real K * u q ≤ 14 * Metric.diam K * L * volume.real K := by
  have e := increment h hk hq hs hu hg hL hm (R := 1) (r := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [avg,contract,setIntegral_const] using e

theorem oscillation (h : Convex ℝ K) (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hs : Supporting K u g) (hu : ContinuousOn u K)
    (hg : IntegrableOn (fun y => ‖g y‖^3) K volume)
    {L : ℝ} (hL : 0 < L) (hm : (∫ y in K, ‖g y‖^3) ≤ volume.real K * L^3)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    |u x - u y| ≤ 28 * Metric.diam K * L := by
  have hm' : 0 < volume.real K := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    hk.measure_ne_top
  have bound {a b : Plane} (ha : a ∈ K) (hb : b ∈ K) : u a - u b ≤ 28 * Metric.diam K * L := by
    apply le_of_mul_le_mul_left _ hm'
    linarith [upper h hk ha hs hu hg hL hm,lower h hk hb hs hu hg hL hm]
  exact abs_sub_le_iff.mpr ⟨bound hx hy,bound hy hx⟩

/-- For any diffeomorphic parametrization with this range and inverse, the
third moment on the body is exactly a weighted third moment in primal coordinates. -/
theorem transport (h : Convex ℝ K) (p : Plane → Plane)
    (hp : Differentiable ℝ p) (hi : Function.Injective p) (hr : range p = interior K)
    (hl : Function.LeftInverse g p)
    (hm : Integrable (fun x => |(fderiv ℝ p x).det| * ‖x‖^3)) :
    IntegrableOn (fun y => ‖g y‖^3) K volume ∧
      (∫ y in K, ‖g y‖^3) = ∫ x, |(fderiv ℝ p x).det| * ‖x‖^3 := by
  have e : volume.restrict (interior K) = volume.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (h.addHaar_frontier volume)⟩
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (hp x).hasFDerivAt.hasFDerivWithinAt) hi.injOn (fun y => ‖g y‖^3)
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (hp x).hasFDerivAt.hasFDerivWithinAt) hi.injOn (fun y => ‖g y‖^3)
  simp only [image_univ,hr,IntegrableOn,e,Measure.restrict_univ,smul_eq_mul,hl _] at h₁ h₂
  exact ⟨h₁.mpr hm,h₂⟩

theorem dual_support (U : Dual K) : Supporting K U.u U.g := by
  intro x hx y hy
  have hs : U.u (U.q (U.g x)) - dot (U.g x) (U.q (U.g x)) ≤ U.u y - dot (U.g x) y :=
    (U.reaches (U.g x)).choose_spec.2.2 y hy
  rw [U.left x hx] at hs
  simp [dot] at hs ⊢
  linarith

theorem dual_bound (U : Dual K) {L : ℝ} (hL : 0 < L)
    (hi : Integrable (fun x => Real.exp (-U.ψ x) * ‖x‖^3))
    (hm : (∫ x, Real.exp (-U.ψ x) * ‖x‖^3) ≤ volume.real K * L^3)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    |U.u x - U.u y| ≤ 28 * Metric.diam K * L := by
  have hl : Function.LeftInverse U.g U.q := U.right
  have det (a : Plane) : |(fderiv ℝ U.q a).det| = Real.exp (-U.ψ a) := by
    have e : (fderiv ℝ U.q a).det = Real.exp (-U.ψ a) := U.solution.jacobian_q a
    rw [e,abs_of_pos (Real.exp_pos _)]
  have hp := transport U.convex U.q U.differentiable_q hl.injective U.image hl
    (by simpa only [det] using hi)
  rw [show (∫ a, |(fderiv ℝ U.q a).det| * ‖a‖^3) =
      ∫ a, Real.exp (-U.ψ a) * ‖a‖^3 by simp only [det]] at hp
  exact oscillation U.convex U.compact ⟨0,U.inside⟩ (dual_support U) U.cont hp.1 hL
    (hp.2.trans_le hm) hx hy

theorem support_of_convex (hc : ConvexOn ℝ K u)
    (hd : ∀ y ∈ interior K, HasFDerivAt u (cot (g y)) y) : Supporting K u g := by
  intro x hx y hy
  let d := y-x
  have line : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t : ℝ => u (x+t • d)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro s hs t ht a b ha hb hab
    have he : x + (a • s + b • t) • d = a • (x+s • d) + b • (x+t • d) := by
      rw [smul_add,smul_add,← mul_smul,← mul_smul,add_add_add_comm,← add_smul,hab,one_smul]
      simp [add_smul]
    dsimp only
    rw [he]
    exact hc.2 (hc.1.add_smul_sub_mem (interior_subset hx) hy hs)
      (hc.1.add_smul_sub_mem (interior_subset hx) hy ht) ha hb hab
  have h' : HasDerivAt (fun t : ℝ => x+t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hu := (hd x hx).comp_hasDerivAt_of_eq 0 h' (by simp)
  have e := line.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hu
  simp [slope_def_field,d,cot_apply] at e
  linarith

/-- Explicit cubic Hölder estimate, including the degenerate zero-moment case. -/
theorem cubic (hk : IsCompact K) (hi : (interior K).Nonempty) (hc : ConvexOn ℝ K u)
    (hd : ∀ y ∈ interior K, HasFDerivAt u (cot (g y)) y) (hu : ContinuousOn u K)
    (hg : IntegrableOn (fun y => ‖g y‖^3) K volume)
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    |u x - u y| ≤ 28 * Metric.diam K *
      (((∫ z in K, ‖g z‖^3) / volume.real K) ^ (1/3 : ℝ)) := by
  let m := volume.real K
  let I := ∫ z in K, ‖g z‖^3
  have hm : 0 < m := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    hk.measure_ne_top
  have hI : 0 ≤ I := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  let L : ℝ := (I/m) ^ (1/3 : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have eq : L^3 = I/m := by
    simpa [L,one_div] using Real.rpow_inv_natCast_pow (div_nonneg hI hm.le)
      (by decide : (3:ℕ) ≠ 0)
  have hlimit : Tendsto (fun t : ℝ => 28 * Metric.diam K * t) (𝓝[>] L)
      (𝓝 (28 * Metric.diam K * L)) :=
    (show Continuous (fun t : ℝ => 28 * Metric.diam K * t) by fun_prop).continuousWithinAt
  apply ge_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin] with t ht
  change L < t at ht
  apply oscillation hc.1 hk hi (support_of_convex hc hd) hu hg (hl.trans_lt ht) _ hx hy
  rw [mul_comm]
  exact (div_le_iff₀ hm).mp (eq ▸ pow_le_pow_left₀ hl ht.le 3 : I/m ≤ t^3)

/-- A Legendre transform over a compact body with an attained supremum. -/
def Transform (K : Set Plane) (u f : Plane → ℝ) :=
  ∀ x, (∀ y ∈ K, dot x y - u y ≤ f x) ∧ ∃ y ∈ K, f x = dot x y - u y

theorem dual_transform (U : Dual K) : Transform K U.u U.ψ := by
  intro x
  refine ⟨?_,U.q x,interior_subset (U.mem x),rfl⟩
  intro y hy
  have e : U.u (U.q x) - dot x (U.q x) ≤ U.u y - dot x y :=
    (U.reaches x).choose_spec.2.2 y hy
  unfold Dual.ψ
  linarith

theorem transform_oscillation {v f k : Plane → ℝ} {A B : ℝ}
    (hf : Transform K u f) (hk : Transform K v k)
    (hu : ∀ x ∈ K, ∀ y ∈ K, |u x - u y| ≤ A)
    (hv : ∀ x ∈ K, ∀ y ∈ K, |v x - v y| ≤ B) (x y : Plane) :
    |(f x - k x) - (f y - k y)| ≤ A+B := by
  have h (a b : Plane) : (f a - k a) - (f b - k b) ≤ A+B := by
    obtain ⟨p,hp,ep⟩ := (hf a).2
    obtain ⟨q,hq,eq⟩ := (hk b).2
    linarith [(abs_le.mp (hu q hq p hp)).2,(abs_le.mp (hv p hp q hq)).2,
      (hk a).1 p hp,(hf b).1 q hq]
  exact abs_sub_le_iff.mpr ⟨h x y,h y x⟩

theorem zero_mean {v : Plane → ℝ} {A : ℝ}
    (μ : Measure Plane) [IsFiniteMeasure μ] (hm : 0 < μ.real univ)
    (hi : Integrable v μ) (he : (∫ y, v y ∂μ) = 0)
    (hv : ∀ x y, |v x - v y| ≤ A) (x : Plane) : |v x| ≤ A := by
  have h₁ := integral_mono (μ := μ) ((integrable_const (v x)).sub hi)
    (integrable_const A) (fun y => (abs_sub_le_iff.mp (hv x y)).1)
  have h₂ := integral_mono (μ := μ) (hi.sub (integrable_const (v x)))
    (integrable_const A) (fun y => (abs_sub_le_iff.mp (hv x y)).2)
  simp only [Pi.sub_apply,integral_sub (integrable_const _) hi,
    integral_sub hi (integrable_const _),integral_const,smul_eq_mul,he] at h₁ h₂
  refine abs_le.mpr ⟨?_,?_⟩
  · apply le_of_mul_le_mul_left _ hm
    linarith
  · apply le_of_mul_le_mul_left _ hm
    linarith

/-- The determinant-weighted third moment controls the dual on the whole body.
This version does not assume the endpoint equation. -/
theorem from_primal (hk : IsCompact K) (hi : (interior K).Nonempty) (hc : ConvexOn ℝ K u)
    (hd : ∀ y ∈ interior K, HasFDerivAt u (cot (g y)) y) (hu : ContinuousOn u K)
    (p : Plane → Plane) (hp : Differentiable ℝ p) (hr : range p = interior K)
    (hl : Function.LeftInverse g p)
    (hm : Integrable (fun x => |(fderiv ℝ p x).det| * ‖x‖^3))
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    |u x - u y| ≤ 28 * Metric.diam K *
      (((∫ z, |(fderiv ℝ p z).det| * ‖z‖^3) / volume.real K) ^ (1/3 : ℝ)) := by
  obtain ⟨hg,he⟩ := transport hc.1 p hp hl.injective hr hl hm
  rw [← he]
  exact cubic hk hi hc hd hu hg hx hy

#print axioms scale
#print axioms increment
#print axioms approach
#print axioms oscillation
#print axioms transport
#print axioms dual_bound
#print axioms cubic
#print axioms from_primal
#print axioms transform_oscillation
#print axioms zero_mean
end PolarVolumes.Transverse.Oscillation


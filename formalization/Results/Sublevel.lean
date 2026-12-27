import Results.CompactCriterion

noncomputable section
namespace PolarVolumes.Transverse.Sublevel
open Area Set MeasureTheory Filter Topology
variable {w : Plane → ℝ} {q : Plane}

def density (w : Plane → ℝ) (x : Plane) := Real.exp (-3 * w x)
def level (w : Plane → ℝ) (q : Plane) := {x | w x ≤ w q + 1}
def mid (q x : Plane) := (1/2:ℝ) • x + (1/2:ℝ) • q
def loss := 4 * Real.exp (-3/2)

lemma loss_lt_one : loss < 1 := by
  have he : (1+3/32 : ℝ)^16 ≤ Real.exp (3/2) := by
    have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+3/32)
      (show (1:ℝ)+3/32 ≤ Real.exp (3/32) by linarith [Real.add_one_le_exp (3/32)]) 16
    rw [← Real.exp_nat_mul] at e
    norm_num at e ⊢
    exact e
  unfold loss
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  norm_num at he
  linarith

lemma comparison (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x) (x : Plane) :
    density w x ≤ (level w q).indicator (fun _ => density w q) x +
      Real.exp (-3/2) * density w (mid q x) := by
  by_cases hx : x ∈ level w q
  · rw [indicator_of_mem hx]
    apply le_add_of_le_of_nonneg
    · exact Real.exp_le_exp.mpr (by linarith [hq x])
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  rw [indicator_of_notMem hx,zero_add,density,density,← Real.exp_add,Real.exp_le_exp]
  have hl : w (mid q x) ≤ 1/2 * w x + 1/2 * w q :=
    hw.2 (mem_univ x) (mem_univ q) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change ¬ w x ≤ w q + 1 at hx
  linarith

lemma dilate (w : Plane → ℝ) (q : Plane) :
    (∫ x, density w (mid q x)) = 4 * ∫ x, density w x := by
  have e := Measure.integral_comp_smul volume
    (fun y : Plane => density w (y + (1/2:ℝ) • q)) (1/2)
  rw [integral_add_right_eq_self] at e
  norm_num [mid,Plane] at e ⊢
  exact e

theorem mass_bound (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x)
    (hk : IsCompact (level w q)) (hi : Integrable (density w)) :
    (1-loss) * (∫ x, density w x) ≤ volume.real (level w q) * density w q := by
  have hs : Integrable ((level w q).indicator (fun _ => density w q)) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_ne_top)
  have hm : Integrable (fun x => density w (mid q x)) :=
    (hi.comp_add_right ((1/2:ℝ) • q)).comp_smul (by norm_num : (1/2:ℝ) ≠ 0)
  have e := integral_mono hi (hs.add (hm.const_mul (Real.exp (-3/2)))) (comparison hw hq)
  simp only [Pi.add_apply,integral_add hs (hm.const_mul _),
    integral_indicator_const _ hk.measurableSet,smul_eq_mul,integral_const_mul,dilate] at e
  unfold loss
  linarith

def ballMass (R : ℝ) := volume.real (Metric.ball (0:Plane) (1/R))

lemma ballMass_pos {R : ℝ} (hR : 0 < R) : 0 < ballMass R :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self (by positivity : 0 < 1/R)⟩).ne'
    measure_ball_lt_top.ne

theorem lower_mass (w : Plane → ℝ) (q : Plane) {R : ℝ} (hR : 0 < R)
    (hl : ∀ x y, w x - w y ≤ R * ‖x-y‖) (hi : Integrable (density w)) :
    ballMass R * Real.exp (-3 * (w q + 1)) ≤ ∫ x, density w x := by
  have h (x : Plane) (hx : x ∈ Metric.ball q (1/R)) :
      Real.exp (-3 * (w q + 1)) ≤ density w x := by
    rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hR] at hx
    apply Real.exp_le_exp.mpr
    linarith [hl x q]
  have e := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hi.integrableOn Metric.isOpen_ball.measurableSet h
  rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_ball_center] at e
  exact e.trans (setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le))

theorem lower (w : Plane → ℝ) (q : Plane) {R : ℝ} (hR : 0 < R)
    (hl : ∀ x y, w x - w y ≤ R * ‖x-y‖) (hi : Integrable (density w)) :
    -1 - Real.log ((∫ x, density w x) / ballMass R) / 3 ≤ w q := by
  have h := lower_mass w q hR hl hi
  rw [mul_comm,← le_div_iff₀ (ballMass_pos hR)] at h
  have h' := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h'
  linarith

variable {Q : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

def path (f f₀ : Plane → ℝ) (t : ℝ) (x : Plane) := t*f x + (1-t)*f₀ x

theorem path_growth (hf : Growth Q f) (h₀ : Growth Q f₀) (ht : t ∈ Icc (0:ℝ) 1) :
    Growth Q (path f f₀ t) := by
  have ha := ht.1
  have hb := sub_nonneg.mpr ht.2
  constructor
  · obtain ⟨A,hA⟩ := hf.lower
    obtain ⟨B,hB⟩ := h₀.lower
    refine ⟨t*A+(1-t)*B,?_⟩
    intro x y hy
    unfold path
    linarith [mul_le_mul_of_nonneg_left (hA x y hy) ha,
      mul_le_mul_of_nonneg_left (hB x y hy) hb]
  · obtain ⟨A,hA⟩ := hf.upper
    obtain ⟨B,hB⟩ := h₀.upper
    refine ⟨t*A+(1-t)*B,?_⟩
    intro x
    obtain ⟨a,ha',ea⟩ := hA x
    obtain ⟨b,hb',eb⟩ := hB x
    unfold path
    rcases le_total (dot a x) (dot b x) with e|e
    · refine ⟨b,hb',?_⟩
      linarith [mul_le_mul_of_nonneg_left (ea.trans (add_le_add_left e A)) ha,
        mul_le_mul_of_nonneg_left eb hb]
    · refine ⟨a,ha',?_⟩
      linarith [mul_le_mul_of_nonneg_left ea ha,
        mul_le_mul_of_nonneg_left (eb.trans (add_le_add_left e B)) hb]

lemma compact_level (hg : Growth Q w) (hi : (0:Plane) ∈ interior Q)
    (hc : Continuous w) (q : Plane) : IsCompact (level w q) := by
  obtain ⟨δ,hδ,C,h⟩ := box_bound hg hi
  let R := (w q + 1 + C)/δ
  let B := Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)
  apply (show IsCompact B from isCompact_Icc).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro x hx
  change w x ≤ w q + 1 at hx
  have b (i : Fin 2) : |x i| ≤ R := by
    apply (le_div_iff₀ hδ).mpr
    have e := h x i
    simp [tilt,dot] at e
    linarith
  exact ⟨fun i => (abs_le.mp (b i)).1,fun i => (abs_le.mp (b i)).2⟩

lemma mass_eq (hQ : Convex ℝ Q) (hk : IsCompact Q)
    (hp : Differentiable ℝ p) (hj : Function.Injective p)
    (hr : range p = interior Q)
    (he : ∀ x, (fderiv ℝ p x).det = 9 * density w x) :
    Integrable (density w) ∧ (∫ x, density w x) = volume.real Q / 9 := by
  have e : volume.restrict (interior Q) = volume.restrict Q := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (hQ.addHaar_frontier volume)⟩
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (hp x).hasFDerivAt.hasFDerivWithinAt) hj.injOn (fun _ => (1:ℝ))
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (hp x).hasFDerivAt.hasFDerivWithinAt) hj.injOn (fun _ => (1:ℝ))
  have ab (x : Plane) : |(fderiv ℝ p x).det| = 9 * density w x := by
    rw [he,abs_of_pos (by unfold density; positivity : 0 < 9 * density w x)]
  simp only [image_univ,hr,IntegrableOn,e,Measure.restrict_univ,smul_eq_mul,ab,mul_one] at h₁ h₂
  have hi := h₁.mp (integrableOn_const hk.measure_ne_top)
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at h₂
  refine ⟨?_,by linarith⟩
  apply (hi.const_mul (1/9:ℝ)).congr
  exact Eventually.of_forall fun x => by dsimp; ring

def bound (Q : Set Plane) := 1 + 2 * Metric.diam Q

lemma bound_pos (Q : Set Plane) : 0 < bound Q := by
  have hd : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  unfold bound
  positivity

lemma directional_bound (hk : IsCompact Q) (hi : (0:Plane) ∈ interior Q)
    (hc : StrictConvexOn ℝ univ f) (hd : Directional f p)
    (hr : range p = interior Q) (x y : Plane) : f x - f y ≤ bound Q * ‖x-y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  have hs := support_of_strict hc hd x y hxy
  have hx : p x ∈ Q := interior_subset (show p x ∈ interior Q by rw [← hr]; exact mem_range_self x)
  have hb : ‖p x‖ ≤ Metric.diam Q := by
    rw [← dist_zero_right]
    exact Metric.dist_le_diam_of_mem hk.isBounded hx (interior_subset hi)
  have h (i : Fin 2) : |p x i * ((y-x) i)| ≤ Metric.diam Q * ‖x-y‖ := by
    rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs,norm_sub_rev x y]
    exact mul_le_mul ((norm_le_pi_norm (p x) i).trans hb)
      (norm_le_pi_norm (y-x) i) (norm_nonneg _) Metric.diam_nonneg
  have he : |dot (p x) (y-x)| ≤ Metric.diam Q * ‖x-y‖ + Metric.diam Q * ‖x-y‖ :=
    (abs_add_le _ _).trans (add_le_add (h 0) (h 1))
  unfold bound
  linarith [(abs_le.mp he).1,norm_nonneg (x-y)]

theorem path_bounds (hQ : Convex ℝ Q) (hk : IsCompact Q)
    (hi : (0:Plane) ∈ interior Q) (ht : t ∈ Icc (0:ℝ) 1)
    (hf : StrictConvexOn ℝ univ f) (h₀ : StrictConvexOn ℝ univ f₀)
    (cf : Continuous f) (c₀ : Continuous f₀)
    (gf : Growth Q f) (g₀ : Growth Q f₀)
    (df : Directional f p) (d₀ : Directional f₀ p₀)
    (rf : range p = interior Q) (r₀ : range p₀ = interior Q)
    (hp : Differentiable ℝ p)
    (he : ∀ x, (fderiv ℝ p x).det = 9 * density (path f f₀ t) x) :
    let w := path f f₀ t
    ∃ q : Plane, (∀ x, w q ≤ w x) ∧ IsCompact (level w q) ∧
      Metric.ball q (1/bound Q) ⊆ level w q ∧
      (∫ x, density w x) = volume.real Q / 9 ∧
      -1 - Real.log ((volume.real Q / 9) / ballMass (bound Q)) / 3 ≤ w q ∧
      (1-loss) * (volume.real Q / 9) * Real.exp (3*w q) ≤ volume.real (level w q) := by
  let w := path f f₀ t
  have hpt : 0 ≤ t := ht.1
  have hct : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hw : ConvexOn ℝ univ w :=
    (hf.convexOn.smul hpt).add (h₀.convexOn.smul hct)
  have wc : Continuous w := by unfold w path; fun_prop
  have gw : Growth Q w := path_growth gf g₀ ht
  have hj : Function.Injective p := by
    intro x y e
    by_contra hn
    have h₁ := support_of_strict hf df x y hn
    have h₂ := support_of_strict hf df y x (Ne.symm hn)
    rw [e] at h₁
    simp [dot] at h₁ h₂
    linarith
  obtain ⟨hw',mass⟩ := mass_eq hQ hk hp hj rf he
  obtain ⟨q,hq⟩ := tilt_attains gw wc hi
  have min (x : Plane) : w q ≤ w x := by simpa [tilt,dot] using hq x
  have comp := compact_level gw hi wc q
  have lip (x y : Plane) : w x - w y ≤ bound Q * ‖x-y‖ := by
    unfold w path
    linarith [mul_le_mul_of_nonneg_left (directional_bound hk hi hf df rf x y) hpt,
      mul_le_mul_of_nonneg_left (directional_bound hk hi h₀ d₀ r₀ x y) hct]
  have bp := bound_pos Q
  refine ⟨q,min,comp,?_,mass,?_,?_⟩
  · intro x hx
    rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ bp] at hx
    change w x ≤ w q + 1
    linarith [lip x q]
  · rw [← mass]
    exact lower w q bp lip hw'
  · have e := mass_bound hw min comp hw'
    rw [mass,density,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at e
    exact e

lemma path_shift (f f₀ : Plane → ℝ) (c : ℝ) (ht : 0 < t) (x : Plane) :
    density (path (fun y => f y - c / (3*t)) f₀ t) x =
      Real.exp (c - 3 * path f f₀ t x) := by
  unfold density path
  congr 1
  field_simp
  ring

#print axioms loss_lt_one
#print axioms mass_bound
#print axioms lower
#print axioms mass_eq
#print axioms path_bounds
#print axioms path_shift

/-- Convexity on a single segment controls all distances by the sublevel diameter. -/
lemma distance_bound (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x)
    (hk : IsCompact (level w q)) (x : Plane) :
    ‖x-q‖ ≤ (1 + (w x - w q)) * Metric.diam (level w q) := by
  let a := w x - w q
  have ha : 0 ≤ a := sub_nonneg.mpr (hq _)
  let r := (1 + a)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he : r * (1+a) = 1 := inv_mul_cancel₀ (by positivity)
  have hi : q + r • (x-q) ∈ level w q := by
    change w _ ≤ w q + 1
    rw [show q + r • (x-q) = r • x + (1-r) • q by module]
    have e := hw.2 (mem_univ x) (mem_univ q) hr.le (sub_nonneg.mpr hr') (by ring)
    simp only [smul_eq_mul] at e
    unfold a at he
    linarith
  have d := Metric.dist_le_diam_of_mem hk.isBounded hi
    (show q ∈ level w q from by change w q ≤ w q + 1; linarith)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at d
  apply le_of_mul_le_mul_left _ hr
  change _ ≤ r * ((1 + a) * _)
  rw [← mul_assoc,he,one_mul]
  exact d

lemma envelope (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x)
    (hk : IsCompact (level w q)) (x : Plane) :
    ‖x-q‖ ≤ (2 * Metric.diam (level w q)) * Real.exp ((w x-w q)/2) := by
  have hd : 0 ≤ Metric.diam (level w q) := Metric.diam_nonneg
  have e : 1 + (w x - w q) ≤ 2 * Real.exp ((w x - w q)/2) := by
    linarith [Real.add_one_le_exp ((w x-w q)/2)]
  exact (distance_bound hw hq hk x).trans
    ((mul_le_mul_of_nonneg_right e hd).trans (by ring_nf; exact le_rfl))

lemma envelope_density (hw : ConvexOn ℝ univ w) (q x : Plane) :
    Real.exp ((w x-w q)/2)^3 * density w x ≤ density w (mid q x) := by
  have h : w (mid q x) ≤ 1/2 * w x + 1/2 * w q :=
    hw.2 (mem_univ x) (mem_univ q) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← Real.exp_nat_mul,density,density,← Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith

lemma first_bound (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x)
    (hk : IsCompact (level w q)) (x : Plane) :
    ‖x-q‖ * density w x ≤ 2 * Metric.diam (level w q) * density w (mid q x) := by
  have hd : 0 ≤ Metric.diam (level w q) := Metric.diam_nonneg
  have he : 1 ≤ Real.exp ((w x-w q)/2) := Real.one_le_exp_iff.mpr (by linarith [hq x])
  have hp : 0 ≤ density w x := (Real.exp_pos _).le
  calc
    _ ≤ 2 * Metric.diam (level w q) * Real.exp ((w x-w q)/2) * density w x :=
      mul_le_mul_of_nonneg_right (envelope hw hq hk x) hp
    _ ≤ 2 * Metric.diam (level w q) * Real.exp ((w x-w q)/2)^3 * density w x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ he (by decide : 1 ≤ 3)) (by positivity)) hp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (envelope_density hw q x) (by positivity)

theorem translated_third (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x)
    (hk : IsCompact (level w q)) (hc : Continuous w) (hi : Integrable (density w)) (v : Plane) :
    Integrable (fun x => ‖x-v‖^3 * density w x) ∧
      (∫ x, ‖x-v‖^3 * density w x) ≤
        4 * (‖q-v‖ + 2 * Metric.diam (level w q))^3 * ∫ x, density w x := by
  let C := ‖q-v‖ + 2 * Metric.diam (level w q)
  have hd : 0 ≤ Metric.diam (level w q) := Metric.diam_nonneg
  have hp : 0 ≤ C := by unfold C; positivity
  have bound₁ (x : Plane) : ‖x-v‖ ≤ C * Real.exp ((w x-w q)/2) := by
    have he : 1 ≤ Real.exp ((w x-w q)/2) := Real.one_le_exp_iff.mpr (by linarith [hq x])
    have e : ‖x-v‖ ≤ ‖x-q‖ + ‖q-v‖ := by
      simpa [dist_eq_norm] using dist_triangle x q v
    unfold C
    linarith [envelope hw hq hk x,mul_le_mul_of_nonneg_left he (norm_nonneg (q-v))]
  have bound₂ (x : Plane) : ‖x-v‖^3 * density w x ≤ C^3 * density w (mid q x) := by
    calc
      _ ≤ (C * Real.exp ((w x-w q)/2))^3 * density w x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound₁ x) _)
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (envelope_density hw q x) (by positivity)
  have hm : Integrable (fun x => density w (mid q x)) :=
    (hi.comp_add_right ((1/2:ℝ) • q)).comp_smul (by norm_num : (1/2:ℝ) ≠ 0)
  have hi' : Integrable (fun x => ‖x-v‖^3 * density w x) := by
    apply (hm.const_mul (C^3)).mono'
    · exact (show Continuous (fun x => ‖x-v‖^3 * density w x) by unfold density; fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold density; positivity : 0 ≤ ‖x-v‖^3 * density w x)]
      exact bound₂ x
  refine ⟨hi',?_⟩
  have e := integral_mono hi' (hm.const_mul (C^3)) bound₂
  rw [integral_const_mul,dilate] at e
  exact e.trans (by unfold C; ring_nf; exact le_rfl)

lemma reference_growth (hg : Growth Q f₀) (hi : (0:Plane) ∈ interior Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, δ * ‖x‖ ≤ f₀ x - f₀ 0 + C := by
  obtain ⟨δ,hδ,B,h⟩ := box_bound hg hi
  simp only [tilt,dot,Pi.zero_apply,zero_mul,add_zero,sub_zero] at h
  refine ⟨δ,hδ,f₀ 0+B,?_,?_⟩
  · simpa using h 0 0
  intro x
  rw [mul_comm,← le_div_iff₀ hδ,pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs,le_div_iff₀ hδ]
  linarith [h x i]

/-- The supporting plane is based at x and tested at x−q, so the directional
pairing with q is an upper bound on the drop from x to x−q. -/
lemma displacement (hf : StrictConvexOn ℝ univ f₀) (hd : Directional f₀ p₀)
    {δ C R : ℝ} (hg : ∀ x, δ * ‖x‖ ≤ f₀ x - f₀ 0 + C)
    (hl : ∀ x y, f₀ x - f₀ y ≤ R * ‖x-y‖) (x q : Plane) :
    δ * ‖q‖ - C ≤ dot (p₀ x) q + 2 * R * ‖x-q‖ := by
  have hdrop : f₀ x - f₀ (x-q) ≤ dot (p₀ x) q := by
    by_cases e : x = x-q
    · have eq : q = 0 := by simpa using e.symm
      simp [eq,dot]
    have e' := support_of_strict hf hd x (x-q) e
    simp [dot] at e' ⊢
    linarith
  have e := hl q x
  rw [norm_sub_rev] at e
  have e' := hl (x-q) 0
  rw [sub_zero] at e'
  linarith [hg q]

theorem center (hw : ConvexOn ℝ univ w) (hq : ∀ x, w q ≤ w x)
    (hk : IsCompact (level w q)) (hi : Integrable (density w))
    (hm : 0 < ∫ x, density w x)
    (hf : StrictConvexOn ℝ univ f₀) (hd : Directional f₀ p₀)
    {δ C R : ℝ} (hR : 0 ≤ R) (hg : ∀ x, δ * ‖x‖ ≤ f₀ x - f₀ 0 + C)
    (hl : ∀ x y, f₀ x - f₀ y ≤ R * ‖x-y‖)
    (hp : Integrable (fun x => dot (p₀ x) q * density w x))
    (he : (∫ x, dot (p₀ x) q * density w x) = 0) :
    δ * ‖q‖ ≤ C + 16 * R * Metric.diam (level w q) := by
  have hb : Integrable (fun x => density w (mid q x)) :=
    (hi.comp_add_right ((1/2:ℝ) • q)).comp_smul (by norm_num : (1/2:ℝ) ≠ 0)
  have e := integral_mono (hi.const_mul (δ*‖q‖ - C))
    (hp.add (hb.const_mul (4 * R * Metric.diam (level w q)))) (by
      intro x
      simp only [Pi.add_apply]
      have hx : 0 ≤ density w x := (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right (displacement hf hd hg hl x q) hx,
        mul_le_mul_of_nonneg_left (first_bound hw hq hk x) hR])
  simp only [Pi.add_apply,integral_add hp (hb.const_mul _),integral_const_mul,dilate,he] at e
  apply le_of_mul_le_mul_right _ hm
  linarith

/-- Integrating a derivative of a translate of the density needs no decay
assumption on its derivatives beyond a bounded directional slope. -/
theorem weighted_derivative (z : Plane) {d : Plane → ℝ} {R B : ℝ}
    (cw : Continuous w) (cd : Continuous d)
    (dw : ∀ x, HasDerivAt (fun a : ℝ => w (x + a • z)) (d x) 0)
    (lb : ∀ x y, w x - w y ≤ R * ‖x-y‖) (hR : 0 ≤ R)
    (hb : ∀ x, |d x| ≤ B) (hi : Integrable (density w)) :
    (∫ x, d x * density w x) = 0 := by
  let F := fun a : ℝ => fun x : Plane => density w (x + a • z)
  let F' := fun a : ℝ => fun x : Plane => (-3:ℝ) * (d (x + a • z) * F a x)
  let C := 3 * (B * Real.exp (3 * (R*‖z‖)))
  have he (x : Plane) (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) :
      ‖F' a x‖ ≤ C * density w x := by
    have hab : |a| ≤ 1 := abs_le.mpr ha
    have h : w x - w (x + a • z) ≤ R * ‖z‖ := by
      have h' := lb x (x + a • z)
      rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hab) hR)
    have hs : F a x ≤ Real.exp (3*(R*‖z‖)) * density w x := by
      rw [density,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hf : 0 < F a x := Real.exp_pos _
    have hb' : 0 ≤ B := (abs_nonneg _).trans (hb x)
    unfold F' C
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hf,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3),
      mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) hs hf.le hb') (by norm_num)
  have deriv (x : Plane) (a : ℝ) : HasDerivAt (fun b => F b x) (F' a x) a := by
    have h := dw (x + a • z)
    have e : (fun b : ℝ => w (x + a • z + b • z)) =
        fun b : ℝ => w (x + (a+b) • z) := by
      funext b
      rw [add_smul,add_assoc]
    rw [e] at h
    have h' : HasDerivAt (fun b : ℝ => w (x+b • z)) (d (x+a • z)) a := by
      simpa only [add_neg_cancel_left] using HasDerivAt.comp_const_add
        (f := fun b : ℝ => w (x+(a+b) • z)) (f' := d (x+a • z)) (-a) a (by simpa using h)
    convert (h'.const_mul (-3:ℝ)).exp using 1
    · rfl
    unfold F' F density
    ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := 0) (bound := fun x => C * density w x)
    (Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall (fun a =>
      (show Continuous (F a) by unfold F density; fun_prop).aestronglyMeasurable))
    (by simpa [F] using hi)
    (show Continuous (F' 0) by unfold F' F density; fun_prop).aestronglyMeasurable
    (Eventually.of_forall he) (hi.const_mul C) (Eventually.of_forall fun x a _ => deriv x a)
  have e : (fun a => ∫ x, F a x) = fun _ => ∫ x, density w x := by
    funext a
    exact integral_add_right_eq_self (density w) (a • z)
  rw [e] at hd
  have eq := hd.2.unique (hasDerivAt_const _ _)
  simp only [F',F,zero_smul,add_zero,integral_const_mul] at eq
  linarith

lemma paired_int (hk : IsCompact Q) (hr : range p = interior Q)
    (cp : Continuous p) (cw : Continuous w) (hi : Integrable (density w)) (z : Plane) :
    Integrable (fun x => dot (p x) z * density w x) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := fun y => dot y z) (by unfold dot; fun_prop)
  apply (hi.const_mul B).mono'
  · exact (show Continuous (fun x => dot (p x) z * density w x) by unfold density dot; fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    have hx : p x ∈ Q := interior_subset (show p x ∈ interior Q by rw [← hr]; exact mem_range_self x)
    have h : 0 < density w x := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos h,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB _ hx) h.le

theorem paired_zero (hQ : Convex ℝ Q) (b : PolarMoment.Balanced Q)
    (hp : Differentiable ℝ p) (hj : Function.Injective p)
    (hr : range p = interior Q) (he : ∀ x, (fderiv ℝ p x).det = 9 * density w x)
    (z : Plane) : (∫ x, dot (p x) z * density w x) = 0 := by
  have e : volume.restrict (interior Q) = volume.restrict Q := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (hQ.addHaar_frontier volume)⟩
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (hp x).hasFDerivAt.hasFDerivWithinAt) hj.injOn (fun y => dot y z)
  have ab (x : Plane) : |(fderiv ℝ p x).det| = 9 * density w x := by
    rw [he,abs_of_pos (by unfold density; positivity : 0 < 9 * density w x)]
  have h0 : (∫ y in Q, dot y z) = 0 := by
    have a := b.2.2.2.1
    unfold dot
    rw [integral_add ((a 0).1.integrable.mul_const _) ((a 1).1.integrable.mul_const _),
      integral_mul_const,integral_mul_const,(a 0).2,(a 1).2]
    ring
  simp only [image_univ,hr,e,Measure.restrict_univ,smul_eq_mul,ab,h0] at h
  simp_rw [show ∀ x, 9 * density w x * dot (p x) z = 9 * (dot (p x) z * density w x)
    by intro; ring,integral_const_mul] at h
  linarith

/-- Local path hypotheses at t<1. The first potential has absorbed the path
constant by the shift in path_shift. No uniform bounds are fields of this data. -/
structure AtTime (Q : Set Plane) (f f₀ : Plane → ℝ) (p p₀ : Plane → Plane) (t : ℝ) : Prop where
  convex : Convex ℝ Q
  compact : IsCompact Q
  inside : (0:Plane) ∈ interior Q
  balanced : PolarMoment.Balanced Q
  time : t ∈ Ico (0:ℝ) 1
  strict : StrictConvexOn ℝ univ f
  strict₀ : StrictConvexOn ℝ univ f₀
  cont : Continuous f
  cont₀ : Continuous f₀
  growth : Growth Q f
  growth₀ : Growth Q f₀
  grad : Directional f p
  grad₀ : Directional f₀ p₀
  image : range p = interior Q
  image₀ : range p₀ = interior Q
  smooth : Differentiable ℝ p
  grad_cont₀ : Continuous p₀
  equation : ∀ x, (fderiv ℝ p x).det = 9 * density (path f f₀ t) x

namespace AtTime
variable (P : AtTime Q f f₀ p p₀ t)

include P

theorem injective : Function.Injective p := by
  intro x y e
  by_contra hn
  have h₁ := support_of_strict P.strict P.grad x y hn
  have h₂ := support_of_strict P.strict P.grad y x (Ne.symm hn)
  rw [e] at h₁
  simp [dot] at h₁ h₂
  linarith

theorem reference_zero (z : Plane) :
    (∫ x, dot (p₀ x) z * density (path f f₀ t) x) = 0 := by
  let w := path f f₀ t
  let d := fun x => t * dot (p x) z + (1-t) * dot (p₀ x) z
  have ht := P.time.1
  have h' := sub_pos.mpr P.time.2
  have cw : Continuous w := (continuous_const.mul P.cont).add (continuous_const.mul P.cont₀)
  have cd : Continuous d := by
    have h₁ := P.smooth.continuous
    have h₂ := P.grad_cont₀
    unfold d dot
    fun_prop
  have hd (x : Plane) : HasDerivAt (fun a : ℝ => w (x + a • z)) (d x) 0 :=
    ((P.grad x z).const_mul t).add ((P.grad₀ x z).const_mul (1-t))
  have lip (x y : Plane) : w x - w y ≤ bound Q * ‖x-y‖ := by
    unfold w path
    linarith [mul_le_mul_of_nonneg_left
      (directional_bound P.compact P.inside P.strict P.grad P.image x y) ht,
      mul_le_mul_of_nonneg_left
      (directional_bound P.compact P.inside P.strict₀ P.grad₀ P.image₀ x y) h'.le]
  obtain ⟨B,hB⟩ := P.compact.exists_bound_of_continuousOn (f := fun y => dot y z)
    (by unfold dot; fun_prop)
  have hb (x : Plane) : |d x| ≤ B := by
    have ha : p x ∈ Q := interior_subset (by rw [← P.image]; exact mem_range_self x)
    have hc : p₀ x ∈ Q := interior_subset (by rw [← P.image₀]; exact mem_range_self x)
    have he : d x = dot (t • p x + (1-t) • p₀ x) z := by simp [d,dot]; ring
    rw [he,← Real.norm_eq_abs]
    exact hB _ (P.convex ha hc ht h'.le (by ring))
  have hi := (mass_eq P.convex P.compact P.smooth P.injective P.image P.equation).1
  have hz := weighted_derivative z cw cd hd lip (bound_pos Q).le hb hi
  have h₁ := paired_int P.compact P.image P.smooth.continuous cw hi z
  have h₂ := paired_int P.compact P.image₀ P.grad_cont₀ cw hi z
  have h₃ := paired_zero P.convex P.balanced P.smooth P.injective P.image P.equation z
  have ex (x : Plane) : d x * density w x = t * (dot (p x) z * density w x) +
      (1-t) * (dot (p₀ x) z * density w x) := by unfold d; ring
  simp_rw [ex] at hz
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    h₃,mul_zero,zero_add] at hz
  exact (mul_eq_zero.mp hz).resolve_left h'.ne'

def radiusBound (Q : Set Plane) (δ C D : ℝ) := (C + 16 * bound Q * D) / δ

/-- The right side is uniform as soon as the sublevel diameters are uniform.
The constants δ and C come solely from the fixed reference potential. -/
theorem third_moment {δ C : ℝ} (hδ : 0 < δ)
    (href : ∀ a, δ * ‖a‖ ≤ f₀ a - f₀ 0 + C)
    (hq : ∀ x, path f f₀ t q ≤ path f f₀ t x) {D : ℝ}
    (hD : Metric.diam (level (path f f₀ t) q) ≤ D) :
    ‖q‖ ≤ radiusBound Q δ C D ∧
    Integrable (fun x => |(fderiv ℝ p x).det| * ‖x‖^3) ∧
    (∫ x, |(fderiv ℝ p x).det| * ‖x‖^3) ≤
      4 * (radiusBound Q δ C D + 2 * D)^3 * volume.real Q := by
  let w := path f f₀ t
  have ht := P.time.1
  have h' := sub_pos.mpr P.time.2
  have cw : Continuous w := (continuous_const.mul P.cont).add (continuous_const.mul P.cont₀)
  have hw : ConvexOn ℝ univ w :=
    (P.strict.convexOn.smul ht).add (P.strict₀.convexOn.smul h'.le)
  have hk := compact_level (path_growth P.growth P.growth₀ ⟨ht,P.time.2.le⟩) P.inside cw q
  obtain ⟨hi,hm⟩ := mass_eq P.convex P.compact P.smooth P.injective P.image P.equation
  have pos : 0 < ∫ x, density w x := by
    unfold w
    rw [hm]
    exact div_pos P.balanced.1 (by norm_num)
  have b := center hw hq hk hi pos P.strict₀ P.grad₀ (bound_pos Q).le href
    (directional_bound P.compact P.inside P.strict₀ P.grad₀ P.image₀)
    (paired_int P.compact P.image₀ P.grad_cont₀ cw hi q) (P.reference_zero q)
  have qbound : ‖q‖ ≤ radiusBound Q δ C D := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD
      (mul_nonneg (by norm_num) (bound_pos _).le)))
  obtain ⟨ht₁,ht₂⟩ := translated_third hw hq hk cw hi 0
  have he (x : Plane) : |(fderiv ℝ p x).det| * ‖x‖^3 =
      9 * (‖x-(0:Plane)‖^3 * density w x) := by
    rw [P.equation,abs_of_pos (by unfold density; positivity :
      0 < 9 * density (path f f₀ t) x)]
    unfold w
    rw [sub_zero]
    ring
  simp_rw [he]
  refine ⟨qbound,ht₁.const_mul 9,?_⟩
  rw [integral_const_mul]
  have hr : ‖q - 0‖ + 2 * Metric.diam (level w q) ≤ radiusBound Q δ C D + 2 * D := by
    rw [sub_zero]
    exact add_le_add qbound (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hd : 0 ≤ Metric.diam (level w q) := Metric.diam_nonneg
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr 3) (by norm_num : (0:ℝ) ≤ 4)) pos.le
  have e := ht₂.trans hb
  unfold w at e
  rw [hm] at e
  linarith

end AtTime

#print axioms reference_growth
#print axioms translated_third
#print axioms displacement
#print axioms center
#print axioms weighted_derivative
#print axioms paired_zero
#print axioms AtTime.reference_zero
#print axioms AtTime.third_moment

end PolarVolumes.Transverse.Sublevel


import Results.Oscillation
import Results.Sublevel

noncomputable section
namespace PolarVolumes.Transverse.MaxTriangle
open Area Set MeasureTheory Filter Topology

variable {Q S : Set Plane} {q x : Plane}

def shrink (q x y : Plane) := (1/3:ℝ) • y + ((1/3:ℝ) • q + (1/3:ℝ) • x)

lemma compact_shrink (h : IsCompact S) (q x : Plane) : IsCompact (shrink q x '' S) :=
  h.image (by unfold shrink; fun_prop)

lemma shrink_volume (h : IsCompact S) (q x : Plane) :
    volume.real (shrink q x '' S) = volume.real S / 9 := by
  have D (y : Plane) : HasFDerivAt (shrink q x) ((1/3:ℝ) • ContinuousLinearMap.id ℝ Plane) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) (x := y)).const_smul (1/3:ℝ)).add_const _
  have J : ((1/3:ℝ) • ContinuousLinearMap.id ℝ Plane).det = (1/3:ℝ)^2 := by
    change LinearMap.det ((1/3:ℝ) • (LinearMap.id : Plane →ₗ[ℝ] Plane)) = _
    rw [LinearMap.det_smul,LinearMap.det_id]
    simp [Plane]
  have inj : Function.Injective (shrink q x) := by
    intro a b e
    have he : (1/3:ℝ) • a = (1/3:ℝ) • b := add_right_cancel e
    simpa [inv_smul_smul₀ (by norm_num : (1/3:ℝ) ≠ 0)] using
      congrArg (fun v : Plane => (1/3:ℝ)⁻¹ • v) he
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := shrink q x)
    (f' := fun _ => (1/3:ℝ) • ContinuousLinearMap.id ℝ Plane)
    volume h.measurableSet (fun y _ => (D y).hasFDerivWithinAt) inj.injOn (fun _ => (1:ℝ))
  simp only [J,abs_of_nonneg (sq_nonneg (1/3:ℝ)),setIntegral_const,smul_eq_mul] at eq
  linarith

def box (R : ℝ) := Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)

lemma box_volume {R : ℝ} (hr : 0 ≤ R) : volume.real (box R) = (2*R)^2 := by
  rw [measureReal_def,box,Real.volume_Icc_pi]
  simp
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ R + R)]
  ring

lemma strip_aux {R : ℝ} (hr : 0 ≤ R) (v : Plane) (a b : ℝ)
    (h₁ : ∀ y ∈ S, |dot y v| ≤ R) (h₂ : ∀ y ∈ S, |a*y 0 + b*y 1| ≤ R) :
    |v 0*b-v 1*a| * volume.real S ≤ (2*R)^2 := by
  have e : mv (v 0) (v 1) a b '' S ⊆ box R := by
    rintro _ ⟨y,hy,rfl⟩
    have h : |v 0 * y 0 + v 1 * y 1| ≤ R := by simpa [dot,mul_comm] using h₁ y hy
    constructor <;> intro i <;> fin_cases i
    · exact (mv_zero _ _ _ _ y).symm ▸ (abs_le.mp h).1
    · exact (mv_one _ _ _ _ y).symm ▸ (abs_le.mp (h₂ y hy)).1
    · exact (mv_zero _ _ _ _ y).symm ▸ (abs_le.mp h).2
    · exact (mv_one _ _ _ _ y).symm ▸ (abs_le.mp (h₂ y hy)).2
  have m := measureReal_mono (μ := volume) e
    (show volume (box R) ≠ ⊤ from isCompact_Icc.measure_ne_top)
  rw [box_volume hr,measureReal_def,image_vol,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at m
  exact m

theorem strip_bound {R m : ℝ} (hr : 0 ≤ R) (hm : 0 < m) (hm' : m ≤ volume.real S)
    (v : Plane) (h₁ : ∀ y ∈ S, |dot y v| ≤ R) (h₂ : ∀ y ∈ S, ‖y‖ ≤ R) :
    ‖v‖ ≤ (2*R)^2 / m := by
  have hi (y : Plane) (hy : y ∈ S) (j : Fin 2) : |y j| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm y j).trans (h₂ y hy)
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs,le_div_iff₀ hm]
  refine (mul_le_mul_of_nonneg_left hm' (abs_nonneg _)).trans ?_
  fin_cases i
  · simpa using strip_aux hr v 0 1 h₁ (by intro y hy; simpa using hi y hy 1)
  · simpa using strip_aux hr v 1 0 h₁ (by intro y hy; simpa using hi y hy 0)

lemma three (h : Convex ℝ S) (hq : q ∈ S) (hx : x ∈ S) {y : Plane} (hy : y ∈ S) :
    shrink q x y ∈ S := by
  have e := h hq hx (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have a := h hy e (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  convert a using 1
  unfold shrink
  module

lemma shift_strip (h : Convex ℝ S) (hq : q ∈ S) (hx : x ∈ S) {y : Plane}
    (hy : y ∈ shrink q x '' S) :
    y ∈ S ∧ y + (1/3:ℝ) • (x-q) ∈ S ∧ y - (1/3:ℝ) • (x-q) ∈ S := by
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨three h hq hx hv,?_,?_⟩
  · convert three h hx hx hv using 1
    unfold shrink
    module
  · convert three h hq hq hv using 1
    unfold shrink
    module

variable {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

lemma grad_semipositive (hf : StrictConvexOn ℝ univ f) (hp : Directional f p)
    (hd : Differentiable ℝ p) (u d : Plane) :
    0 ≤ dot (fderiv ℝ p u d) d := by
  let l := fun a : ℝ => u + a • d
  let F := fun a => cot d (p (l a))
  have h : Monotone F := by
    intro a b hab
    by_cases e : l a = l b
    · simp [F,e]
    have hlt : a < b := lt_of_le_of_ne hab (by intro e'; exact e (congrArg l e'))
    have e₁ := support_of_strict hf hp (l a) (l b) e
    have e₂ := support_of_strict hf hp (l b) (l a) (Ne.symm e)
    have e₃ : l b - l a = (b-a) • d := by unfold l; module
    have e₄ : l a - l b = (a-b) • d := by unfold l; module
    rw [e₃,dot_smul] at e₁
    rw [e₄,dot_smul] at e₂
    unfold F
    rw [cot_apply,cot_apply,show dot d (p (l a)) = dot (p (l a)) d by simp [dot,mul_comm],
      show dot d (p (l b)) = dot (p (l b)) d by simp [dot,mul_comm]]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith
  have dv : HasDerivAt l d 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add u
  have e := (hd u).hasFDerivAt.comp_hasDerivAt_of_eq 0 dv (by simp [l])
  have df : HasDerivAt F (dot (fderiv ℝ p u d) d) 0 := by
    simpa [F,Function.comp_def,cot_apply,dot,mul_comm] using! (cot d).hasFDerivAt.comp_hasDerivAt 0 e
  rw [← df.deriv]
  exact h.deriv_nonneg

lemma grad_symmetry (hf : Differentiable ℝ f) (hp : Directional f p)
    (hd : Differentiable ℝ p) (u v z : Plane) :
    dot (fderiv ℝ p u v) z = dot (fderiv ℝ p u z) v := by
  have h (x : Plane) : HasFDerivAt f ((cotL ∘ p) x) x := by
    have e : fderiv ℝ f x = cot (p x) := by
      ext d
      have dv : HasDerivAt (fun a : ℝ => x + a • d) d 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
      exact ((hf x).hasFDerivAt.comp_hasDerivAt_of_eq 0 dv (by simp)).unique (hp x d)
    rw [Function.comp_apply,show cotL (p x) = cot (p x) from rfl,← e]
    exact (hf x).hasFDerivAt
  exact second_derivative_symmetric_of_eventually_of_real
    (Eventually.of_forall h) (cotL.hasFDerivAt.comp u (hd u).hasFDerivAt) v z

lemma det_semipositive (a b c d : ℝ)
    (h : ∀ x y : ℝ, 0 ≤ (x*a + y*b)*x + (x*c + y*d)*y) : 0 ≤ a*d-b*c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  rcases ha.eq_or_lt with e|e
  · rw [← e] at h ⊢
    have hc : b+c = 0 := by
      have h' := h (-d-1) (b+c)
      nlinarith [sq_nonneg (b+c)]
    rw [show c = -b by linarith]
    nlinarith [sq_nonneg b]
  · apply nonneg_of_mul_nonneg_right _ e
    linarith [h (-b) a]

lemma mixed (a b d e f g h : ℝ) (ha : 0 ≤ a) (hd : 0 < a*d-b*b)
    (hn : ∀ x y : ℝ, 0 ≤ (x*e + y*f)*x + (x*g + y*h)*y)
    (ht : t ∈ Icc (0:ℝ) 1) :
    t^2*(a*d-b*b) ≤
    (t*a+(1-t)*e)*(t*d+(1-t)*h) - (t*b+(1-t)*f)*(t*b+(1-t)*g) := by
  have he : 0 ≤ e := by simpa using hn 1 0
  have ha' : 0 < a := lt_of_le_of_ne ha (by intro z; rw [← z] at hd; nlinarith [sq_nonneg b])
  have hc : 0 ≤ a*h+d*e-b*f-b*g := by
    apply nonneg_of_mul_nonneg_right _ ha'
    linarith [hn (-b) a,mul_nonneg hd.le he]
  linarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hc,
    mul_nonneg (sq_nonneg (1-t)) (det_semipositive _ _ _ _ hn)]

def E : Plane := Pi.single 0 1
def F : Plane := Pi.single 1 1

lemma det_eq (A : Plane →L[ℝ] Plane) :
    A.det = A E 0 * A F 1 - A F 0 * A E 1 := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  rfl

lemma det_blend (A B : Plane →L[ℝ] Plane)
    (ha : ∀ d, 0 ≤ dot (A d) d) (hb : ∀ d, 0 ≤ dot (B d) d)
    (hs : ∀ d e, dot (A d) e = dot (A e) d) (hp : 0 < A.det)
    (ht : t ∈ Icc (0:ℝ) 1) :
    t^2*A.det ≤ (t • A + (1-t) • B).det := by
  have h₁ : 0 ≤ A E 0 := by simpa [dot,E,Pi.single_apply] using ha E
  have h₂ : A E 1 = A F 0 := by simpa [dot,E,F,Pi.single_apply] using hs E F
  have h₃ (x y : ℝ) : 0 ≤ (x*B E 0+y*B F 0)*x + (x*B E 1+y*B F 1)*y := by
    have e := hb (x • E + y • F)
    rw [map_add,map_smul,map_smul] at e
    simpa [dot,E,F,Pi.single_apply] using e
  rw [det_eq,h₂] at hp
  rw [det_eq,det_eq]
  simp only [add_apply,smul_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,h₂]
  exact mixed _ _ _ _ _ _ _ h₁ hp h₃ ht

open Sublevel

def blend (p p₀ : Plane → Plane) (t : ℝ) (x : Plane) := t • p x + (1-t) • p₀ x

variable (P : AtTime Q f f₀ p p₀ t)
include P

theorem det_lower (df : Differentiable ℝ f) (d₀ : Differentiable ℝ p₀) (z : Plane) :
    9 * t^2 * density (path f f₀ t) z ≤ (fderiv ℝ (blend p p₀ t) z).det := by
  have h := ((P.smooth z).hasFDerivAt.const_smul t).add ((d₀ z).hasFDerivAt.const_smul (1-t))
  have e : fderiv ℝ (blend p p₀ t) z =
      t • fderiv ℝ p z + (1-t) • fderiv ℝ p₀ z := h.fderiv
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨P.time.1,P.time.2.le⟩
  have hd : 0 < (fderiv ℝ p z).det := by rw [P.equation]; unfold density; positivity
  have a := det_blend _ _ (grad_semipositive P.strict P.grad P.smooth z)
    (grad_semipositive P.strict₀ P.grad₀ d₀ z) (grad_symmetry df P.grad P.smooth z) hd ht
  rw [e]
  rw [P.equation] at a
  linarith

theorem blend_support : StrictSupport (path f f₀ t) (blend p p₀ t) := by
  intro a b e
  have h := mul_le_mul_of_nonneg_left (support_of_strict P.strict P.grad a b e).le P.time.1
  have h' := mul_lt_mul_of_pos_left (support_of_strict P.strict₀ P.grad₀ a b e)
    (sub_pos.mpr P.time.2)
  rw [show dot (blend p p₀ t a) (b-a) =
      t * dot (p a) (b-a) + (1-t) * dot (p₀ a) (b-a) by simp [blend,dot]; ring]
  unfold path
  linarith

theorem blend_inj : Function.Injective (blend p p₀ t) := by
  intro a b e
  by_contra h
  have h₁ := blend_support P a b h
  have h₂ := blend_support P b a (Ne.symm h)
  rw [e] at h₁
  simp [dot] at h₁ h₂
  linarith

theorem blend_mem (a : Plane) : blend p p₀ t a ∈ Q := by
  have ha : p a ∈ Q := interior_subset (by rw [← P.image]; exact mem_range_self a)
  have hb : p₀ a ∈ Q := interior_subset (by rw [← P.image₀]; exact mem_range_self a)
  exact P.convex ha hb P.time.1 (sub_nonneg.mpr P.time.2.le) (by ring)

lemma path_convex : ConvexOn ℝ univ (path f f₀ t) :=
  (P.strict.convexOn.smul P.time.1).add (P.strict₀.convexOn.smul (sub_nonneg.mpr P.time.2.le))

lemma level_convex (q : Plane) : Convex ℝ (level (path f f₀ t) q) := by
  intro a ha b hb r s hr hs hrs
  let w := path f f₀ t
  have e := (path_convex P).2 (mem_univ a) (mem_univ b) hr hs hrs
  change w a ≤ w q + 1 at ha
  change w b ≤ w q + 1 at hb
  change w _ ≤ _
  refine e.trans ?_
  change r * w a + s * w b ≤ w q + 1
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hr)
    (mul_le_mul_of_nonneg_left hb hs)).trans (by rw [← add_mul,hrs,one_mul])

lemma level_compact (q : Plane) : IsCompact (level (path f f₀ t) q) :=
  compact_level (path_growth P.growth P.growth₀ ⟨P.time.1,P.time.2.le⟩) P.inside
    ((continuous_const.mul P.cont).add (continuous_const.mul P.cont₀)) q

theorem strip (hq : ∀ a, path f f₀ t q ≤ path f f₀ t a)
    (hx : x ∈ level (path f f₀ t) q)
    {a : Plane} (ha : a ∈ shrink q x '' level (path f f₀ t) q) :
    |dot (blend p p₀ t a) (x-q)| ≤ 3 := by
  have hq' : q ∈ level (path f f₀ t) q := by
    change path f f₀ t q ≤ path f f₀ t q + 1
    linarith
  obtain ⟨_,hl,hr⟩ := shift_strip (level_convex P q) hq' hx ha
  let w := path f f₀ t
  let g := blend p p₀ t
  have e (y : Plane) (hy : y ∈ level w q) : dot (g a) (y-a) ≤ 1 := by
    by_cases h : a = y
    · simp [h,dot]
    have he : dot (g a) (y-a) < w y - w a := blend_support P _ _ h
    change w y ≤ w q + 1 at hy
    exact he.le.trans (by linarith [show w q ≤ w a from hq a])
  have e₁ := e _ hl
  have e₂ := e _ hr
  rw [add_sub_cancel_left,dot_smul] at e₁
  rw [sub_right_comm,sub_self,zero_sub,show ∀ d : Plane, dot (g a) (-d) = -dot (g a) d
    by intro d; simp [dot]; ring,dot_smul] at e₂
  change |dot (g a) (x-q)| ≤ 3
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit P in
lemma jacobian_lower {G : Plane → Plane} (hG : Differentiable ℝ G)
    (hi : Function.Injective G) (hk : IsCompact S) {m : ℝ}
    (hd : ∀ z ∈ S, m ≤ (fderiv ℝ G z).det) :
    volume.real S * m ≤ volume.real (G '' S) := by
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := G)
    (f' := fderiv ℝ G) volume hk.measurableSet
    (fun x _ => (hG x).hasFDerivAt.hasFDerivWithinAt) hi.injOn (fun _ => (1:ℝ))
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul (f := G)
    (f' := fderiv ℝ G) volume hk.measurableSet
    (fun x _ => (hG x).hasFDerivAt.hasFDerivWithinAt) hi.injOn (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one,setIntegral_const] at h₁ h₂
  have e := setIntegral_mono_on (integrableOn_const (C := m) hk.measure_ne_top)
    (h₁.mp (integrableOn_const (hk.image hG.continuous).measure_ne_top))
    hk.measurableSet (fun z hz => (hd z hz).trans (le_abs_self _))
  rwa [setIntegral_const,smul_eq_mul,← h₂] at e

def floorArea (Q : Set Plane) (s : ℝ) :=
  s^2 * Real.exp (-3) * ((1-loss) * (volume.real Q / 9))

theorem floor_pos {s : ℝ} (hs : 0 < s) : 0 < floorArea Q s := by
  have hp : 0 < volume.real Q := P.balanced.1
  have hl := sub_pos.mpr loss_lt_one
  unfold floorArea
  positivity

theorem image_lower (df : Differentiable ℝ f) (d₀ : Differentiable ℝ p₀)
    (hq : ∀ a, path f f₀ t q ≤ path f f₀ t a)
    (hx : x ∈ level (path f f₀ t) q) {s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    floorArea Q s ≤ volume.real (blend p p₀ t '' (shrink q x '' level (path f f₀ t) q)) := by
  let w := path f f₀ t
  let T := level w q
  have hq' : q ∈ T := by change w q ≤ w q+1; linarith
  have hj (z : Plane) (hz : z ∈ shrink q x '' T) :
      9 * s^2 * Real.exp (-3 * (w q + 1)) ≤ (fderiv ℝ (blend p p₀ t) z).det := by
    obtain ⟨y,hy,rfl⟩ := hz
    have h : w (shrink q x y) ≤ w q + 1 := three (level_convex P q) hq' hx hy
    refine le_trans ?_ (det_lower P df d₀ _)
    apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst 2) (by norm_num))
      _ (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (by change _ ≤ -3 * w _; linarith)
  have hg : Differentiable ℝ (blend p p₀ t) :=
    (P.smooth.const_smul t).add (d₀.const_smul (1-t))
  have hk := level_compact P q
  have eq := jacobian_lower hg (blend_inj P) (compact_shrink hk q x) hj
  rw [shrink_volume hk] at eq
  obtain ⟨hi,hm⟩ := mass_eq P.convex P.compact P.smooth P.injective P.image P.equation
  have h := mass_bound (path_convex P) hq hk hi
  rw [hm] at h
  refine le_trans ?_ eq
  rw [show -3*(w q+1) = -3 + -3*w q by ring,Real.exp_add]
  unfold floorArea
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s^2*Real.exp (-3))).trans (by
    unfold density w
    exact le_of_eq (by ring))

def stripRadius (Q : Set Plane) (s : ℝ) :=
  (2 * (3 + Metric.diam Q))^2 / floorArea Q s

lemma radius_pos {s : ℝ} (hs : 0 < s) : 0 < stripRadius Q s := by
  have hm := floor_pos P hs
  have h : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  unfold stripRadius
  positivity

variable (df : Differentiable ℝ f) (d₀ : Differentiable ℝ p₀)
    (hq : ∀ a, path f f₀ t q ≤ path f f₀ t a)
    {s : ℝ} (hs : 0 < s) (hst : s ≤ t)
include df d₀ hq hs hst

theorem bounded_level :
    level (path f f₀ t) q ⊆ Metric.closedBall q (stripRadius Q s) := by
  intro a ha
  rw [Metric.mem_closedBall,dist_eq_norm]
  have hd : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  apply strip_bound (by positivity : 0 ≤ 3 + Metric.diam Q) (floor_pos P hs)
    (image_lower P df d₀ hq ha hs hst)
  · rintro _ ⟨y,hy,rfl⟩
    exact (strip P hq ha hy).trans (by linarith)
  · rintro _ ⟨y,_,rfl⟩
    rw [← dist_zero_right]
    exact (Metric.dist_le_diam_of_mem P.compact.isBounded (blend_mem P y)
      (interior_subset P.inside)).trans (by linarith)

theorem diameter :
    Metric.diam (level (path f f₀ t) q) ≤ 2 * stripRadius Q s :=
  Metric.diam_le_of_subset_closedBall (radius_pos P hs).le (bounded_level P df d₀ hq hs hst)

theorem area :
    volume.real (level (path f f₀ t) q) ≤
      volume.real (Metric.closedBall (0:Plane) (stripRadius Q s)) := by
  have he := measureReal_mono (μ := volume) (bounded_level P df d₀ hq hs hst)
    (isCompact_closedBall _ _).measure_ne_top
  rw [Measure.addHaar_real_closedBall_center] at he
  exact he

theorem upper_minimum :
    path f f₀ t q ≤ Real.log
      (volume.real (Metric.closedBall (0:Plane) (stripRadius Q s)) /
        ((1-loss) * (volume.real Q / 9))) / 3 := by
  have hp : 0 < volume.real Q := P.balanced.1
  have hl := sub_pos.mpr loss_lt_one
  have hm : 0 < (1-loss) * (volume.real Q / 9) := by positivity
  obtain ⟨hi,mg⟩ := mass_eq P.convex P.compact P.smooth P.injective P.image P.equation
  have e := mass_bound (path_convex P) hq (level_compact P q) hi
  rw [mg,density,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    mul_comm,← le_div_iff₀ hm] at e
  have l := e.trans (div_le_div_of_nonneg_right (area P df d₀ hq hs hst) hm.le)
  have hl' := Real.log_le_log (Real.exp_pos _) l
  rw [Real.log_exp] at hl'
  linarith

def size (Q : Set Plane) (s δ C : ℝ) :=
  AtTime.radiusBound Q δ C (2 * stripRadius Q s) + 2 * (2 * stripRadius Q s)

variable {δ C : ℝ} (hδ : 0 < δ) (href : ∀ a, δ * ‖a‖ ≤ f₀ a - f₀ 0 + C)
include hδ href

theorem uniform_moment :
    ‖q‖ ≤ AtTime.radiusBound Q δ C (2 * stripRadius Q s) ∧
    Integrable (fun x => |(fderiv ℝ p x).det| * ‖x‖^3) ∧
    (∫ x, |(fderiv ℝ p x).det| * ‖x‖^3) ≤ 4 * (size Q s δ C)^3 * volume.real Q :=
  P.third_moment hδ href hq (diameter P df d₀ hq hs hst)

variable {u : Plane → ℝ}
    (hu : ContinuousOn u Q)
    (hu' : ∀ x, ∀ y ∈ Q, u (p x) - dot x (p x) ≤ u y - dot x y)
include hu hu'

/-- Uniform bound for the dual potential up to the boundary. Only the
attainment identity is required of the Legendre pair, with no PDE for u. -/
theorem oscillation {a b : Plane} (ha : a ∈ Q) (hb : b ∈ Q) :
    |u a - u b| ≤ 28 * Metric.diam Q * (2 * size Q s δ C) := by
  obtain ⟨hB,hi,hm⟩ := uniform_moment P df d₀ hq hs hst hδ href
  let g := Function.invFun p
  have hl : Function.LeftInverse g p := Function.leftInverse_invFun P.injective
  have hsup : Oscillation.Supporting Q u g := by
    intro x hx y hy
    rw [← P.image] at hx
    obtain ⟨z,rfl⟩ := hx
    rw [hl z]
    have he := hu' z y hy
    simp [dot] at he ⊢
    linarith
  obtain ⟨hg,he⟩ := Oscillation.transport P.convex p P.smooth P.injective P.image hl hi
  have hA : 0 < size Q s δ C := by
    unfold size
    exact add_pos_of_nonneg_of_pos ((norm_nonneg _).trans hB)
      (mul_pos two_pos (mul_pos two_pos (radius_pos P hs)))
  refine Oscillation.oscillation P.convex P.compact ⟨0,P.inside⟩ hsup hu hg
    (mul_pos two_pos hA) ?_ ha hb
  rw [he]
  refine hm.trans ?_
  have hp : 0 < volume.real Q := P.balanced.1
  linarith [mul_pos (pow_pos hA 3) hp]

variable (he : ∀ x, f x = dot x (p x) - u (p x))
include he

theorem normalized_bound {u₀ v : Plane → ℝ}
    (ht : Oscillation.Transform Q u₀ f₀)
    {M : ℝ} (hM : ∀ a ∈ Q, ‖u₀ a‖ ≤ M)
    {b : ℝ} (hv : ∀ x, v x = f x - f₀ x + b)
    (μ : Measure Plane) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    (hi : Integrable v μ) (hm : (∫ y, v y ∂μ) = 0) (x : Plane) :
    |v x| ≤ 28 * Metric.diam Q * (2 * size Q s δ C) + 2*M := by
  have htf : Oscillation.Transform Q u f := by
    intro a
    have h : p a ∈ Q := interior_subset (by rw [← P.image]; exact mem_range_self a)
    refine ⟨?_,p a,h,he a⟩
    intro y hy
    linarith [he a,hu' a y hy]
  have h₀ (a : Plane) (ha : a ∈ Q) (b : Plane) (hb : b ∈ Q) : |u₀ a-u₀ b| ≤ 2*M := by
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (by linarith [hM a ha,hM b hb])
  apply Oscillation.zero_mean μ hμ hi hm _ x
  intro a b'
  rw [hv a,hv b',add_sub_add_right_eq_sub]
  exact Oscillation.transform_oscillation htf ht
    (fun _ ha _ hb => oscillation P df d₀ hq hs hst hδ href hu hu' ha hb) h₀ a b'

omit P df d₀ hq hs hst hδ href hu hu' he in
/-- For a fixed reference, one constant works simultaneously for every
admissible time in [s,1), solution, shift and zero-mean normalization. -/
theorem uniform_pathII {u₀ : Plane → ℝ}
    (hk : IsCompact Q) (hi : (0:Plane) ∈ interior Q) (hs : 0 < s)
    (g₀ : Growth Q f₀) (h₀ : Oscillation.Transform Q u₀ f₀) (c₀ : ContinuousOn u₀ Q)
    (d₀ : Differentiable ℝ p₀) :
    ∃ B : ℝ, ∀ (t : ℝ) (f u v : Plane → ℝ) (p : Plane → Plane) (b : ℝ),
      AtTime Q f f₀ p p₀ t → s ≤ t → Differentiable ℝ f →
      ContinuousOn u Q → (∀ x, ∀ y ∈ Q, u (p x) - dot x (p x) ≤ u y - dot x y) →
      (∀ x, f x = dot x (p x) - u (p x)) → (∀ x, v x = f x - f₀ x + b) →
      ∀ (μ : Measure Plane) [IsFiniteMeasure μ], 0 < μ.real univ →
        Integrable v μ → (∫ y, v y ∂μ) = 0 → ∀ x, |v x| ≤ B := by
  obtain ⟨δ,hδ,C,_,href⟩ := reference_growth g₀ hi
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn c₀
  refine ⟨28 * Metric.diam Q * (2 * size Q s δ C) + 2*M,?_⟩
  intro t f u v p b P hst df hu hu' he hv μ _ hμ hv' hm x
  obtain ⟨q,hq,_⟩ := path_bounds P.convex P.compact P.inside ⟨P.time.1,P.time.2.le⟩
    P.strict P.strict₀ P.cont P.cont₀ P.growth P.growth₀ P.grad P.grad₀
    P.image P.image₀ P.smooth P.equation
  exact normalized_bound P df d₀ hq hs hst hδ href hu hu' he h₀ hM hv μ hμ hv' hm x

#print axioms strip_bound
#print axioms det_lower
#print axioms strip
#print axioms image_lower
#print axioms bounded_level
#print axioms diameter
#print axioms area
#print axioms upper_minimum
#print axioms uniform_moment
#print axioms oscillation
#print axioms normalized_bound
#print axioms uniform_pathII
end PolarVolumes.Transverse.MaxTriangle


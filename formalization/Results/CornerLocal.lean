import Results.Clearing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace PolarVolumes.Transverse.Label.Corner
open Area Set Filter Topology
open scoped ContDiff

variable (h : Plane → ℝ) (k : Plane → Plane)

def radial (t : Plane) : Plane := fun i => t i * Real.exp (1 + k t i)

def potential (t : Plane) : ℝ := t 0 + t 1 + dot (k t) t - h t

def weights (t : Plane) : Plane := fun i => Real.exp (-(1 + k t i))

def entropy2 (t : Plane) : ℝ := t 0 * Real.log (t 0) + t 1 * Real.log (t 1)

lemma radial_smooth {t : Plane} (hk : ContDiffAt ℝ ∞ k t) :
    ContDiffAt ℝ ∞ (radial k) t := by
  rw [contDiffAt_pi] at hk ⊢
  intro i
  exact ContDiffAt.mul (by fun_prop) (contDiffAt_const.add (hk i)).exp

lemma radial_derivative {t : Plane} (hk : ContDiffAt ℝ ∞ k t) (u : Plane) (i : Fin 2) :
    fderiv ℝ (radial k) t u i = Real.exp (1 + k t i) * (u i + t i * fderiv ℝ k t u i) := by
  have d := ((radial_smooth k hk).differentiableAt (by simp)).hasFDerivAt
  have kd := (hk.differentiableAt (by simp)).hasFDerivAt
  have y := (hasFDerivAt_apply (𝕜 := ℝ) i (k t)).comp t kd
  have c := (hasFDerivAt_apply (𝕜 := ℝ) i (radial k t)).comp t d
  have he := c.unique ((hasFDerivAt_apply (𝕜 := ℝ) i t).mul (y.const_add 1).exp)
  have hu := DFunLike.congr_fun he u
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    add_apply,smul_apply,smul_eq_mul,Function.comp_apply] at hu
  rw [hu]
  ring

def disc (J : End2) (t : Plane) :=
  (expand J (fun i : Fin 2 => Pi.single i 1) t [0,1]).disc

theorem disc_formula (J : End2) (t : Plane) :
    disc J t = (1 + t 0 * J (Pi.single 0 1) 0) * (1 + t 1 * J (Pi.single 1 1) 1) -
      t 0 * t 1 * J (Pi.single 1 1) 0 * J (Pi.single 0 1) 1 := by
  simp [disc,expand,crossDet,outer,cot_apply,dot,det_two]
  ring

theorem radial_det {t : Plane} (hk : ContDiffAt ℝ ∞ k t) :
    (fderiv ℝ (radial k) t).det =
      Real.exp (1 + k t 0) * Real.exp (1 + k t 1) * disc (fderiv ℝ k t) t := by
  rw [det_two,disc_formula]
  simp only [radial_derivative k hk]
  norm_num [Pi.single_apply]
  ring

theorem nonsingular {t : Plane} (hk : ContDiffAt ℝ ∞ k t) (hp : 0 < disc (fderiv ℝ k t) t) :
    ∃ e : Plane ≃L[ℝ] Plane, HasFDerivAt (radial k) (e : End2) t := by
  let D := fderiv ℝ (radial k) t
  have hd : HasFDerivAt (radial k) D t :=
    ((radial_smooth k hk).differentiableAt (by simp)).hasFDerivAt
  have he : 0 < D.det := by
    rw [show D = _ from rfl,radial_det k hk]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hp
  have hu : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      D.toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr he.ne'
  exact ⟨(LinearEquiv.ofIsUnitDet hu).toContinuousLinearEquiv,hd⟩

theorem cancellation (t : Plane) (ht : ∀ i, 0 < t i) :
    potential h k t =
      dot (fun i => Real.log (radial k t i)) t - (entropy2 t + h t) := by
  simp only [potential,entropy2,radial,dot,Real.log_mul (ht _).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

theorem correspondence (t : Plane) (i : Fin 2) :
    (0 ≤ radial k t i ↔ 0 ≤ t i) ∧ (0 < radial k t i ↔ 0 < t i) ∧
      (radial k t i = 0 ↔ t i = 0) := by
  simp [radial,mul_nonneg_iff_of_pos_right (Real.exp_pos _),
    mul_pos_iff_of_pos_right (Real.exp_pos _), (Real.exp_pos _).ne']

lemma potential_smooth {t : Plane} (hh : ContDiffAt ℝ ∞ h t) (hk : ContDiffAt ℝ ∞ k t) :
    ContDiffAt ℝ ∞ (potential h k) t := by
  have d := contDiffAt_pi.mp hk
  unfold potential dot
  exact ContDiffAt.sub (ContDiffAt.add (by fun_prop)
    (((d 0).mul (by fun_prop)).add ((d 1).mul (by fun_prop)))) hh

/-- The first derivative of the smooth formula is the pullback of a positive
covector. No logarithm or inverse of a vanishing label occurs. -/
lemma potential_derivative {t : Plane} (dh : HasFDerivAt h (cot (k t)) t)
    (hk : ContDiffAt ℝ ∞ k t) : HasFDerivAt (potential h k)
      ((cot (weights k t)).comp (fderiv ℝ (radial k) t)) t := by
  have d := (hk.differentiableAt (by simp)).hasFDerivAt
  have e (i : Fin 2) := ((hasFDerivAt_apply (𝕜 := ℝ) i (k t)).comp t d).mul
    (hasFDerivAt_apply (𝕜 := ℝ) i t)
  have df := (((hasFDerivAt_apply (𝕜 := ℝ) 0 t).add (hasFDerivAt_apply 1 t)).add
    ((e 0).add (e 1))).sub dh
  convert df using 1
  · rfl
  ext u
  simp only [ContinuousLinearMap.comp_apply,cot_apply,dot,weights,Real.exp_neg]
  simp [radial_derivative k hk,cot_apply,dot]
  field_simp
  ring

lemma lifted_derivative (b : Plane → Plane) {r : Plane}
    (hr : ∀ᶠ r' in 𝓝 r, radial k (b r') = r')
    (dh : HasFDerivAt h (cot (k (b r))) (b r))
    (hk : ContDiffAt ℝ ∞ k (b r)) (hb : ContDiffAt ℝ ∞ b r) :
    HasFDerivAt (potential h k ∘ b) (cot (weights k (b r))) r := by
  have db := (hb.differentiableAt (by simp)).hasFDerivAt
  have dw := ((radial_smooth k hk).differentiableAt (by simp)).hasFDerivAt
  have he := (dw.comp r db).unique ((hasFDerivAt_id (𝕜 := ℝ) r).congr_of_eventuallyEq hr)
  have dp := (potential_derivative h k dh hk).comp r db
  rw [ContinuousLinearMap.comp_assoc,he,ContinuousLinearMap.comp_id] at dp
  exact dp

lemma nearby {t : Plane} (hk : ContDiffAt ℝ ∞ k t) (hp : 0 < disc (fderiv ℝ k t) t) :
    ∀ᶠ y in 𝓝 t, 0 < disc (fderiv ℝ k y) y := by
  have dc : ContinuousAt (fderiv ℝ k) t := (hk.fderiv_right (m := 0) (by simp)).continuousAt
  have c : ContinuousAt (fun y => disc (fderiv ℝ k y) y) t := by
    have cw : Continuous (fun w : Plane × End2 => disc w.2 w.1) := by
      simp only [disc_formula]
      fun_prop
    have cj : ContinuousAt (fun y => (y,fderiv ℝ k y)) t := continuousAt_id.prodMk dc
    exact cw.continuousAt.comp (f := fun y => (y,fderiv ℝ k y)) cj
  exact c.eventually (lt_mem_nhds hp)

/-- The smooth potential in radial variables extends across both coordinate axes.
The inverse uses an ordinary open neighborhood of the base point in the real plane.
No boundary values of an inverse are assumed. -/
theorem local_extension (t : Plane)
    (hs : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ h y ∧ ContDiffAt ℝ ∞ k y)
    (hp : 0 < disc (fderiv ℝ k t) t) :
    ∃ b : Plane → Plane,
      (∀ᶠ y in 𝓝 t, b (radial k y) = y) ∧
      ∀ᶠ r in 𝓝 (radial k t),
        radial k (b r) = r ∧
        ContDiffAt ℝ ∞ b r ∧ ContDiffAt ℝ ∞ (potential h k ∘ b) r ∧
        (∀ i, (0 ≤ r i ↔ 0 ≤ b r i) ∧ (0 < r i ↔ 0 < b r i) ∧ (r i = 0 ↔ b r i = 0)) ∧
        ((∀ i, 0 < r i) → (potential h k ∘ b) r =
          dot (fun i => Real.log (r i)) (b r) - (entropy2 (b r) + h (b r))) ∧
        (HasFDerivAt h (cot (k (b r))) (b r) →
          HasFDerivAt (potential h k ∘ b) (cot (weights k (b r))) r) ∧
        (∀ i, 0 < weights k (b r) i) := by
  have hk := hs.self_of_nhds.2
  obtain ⟨e,de⟩ := nonsingular k hk hp
  have hd := radial_smooth k hk
  let E := hd.toOpenPartialHomeomorph (radial k) de (by simp)
  have ht : t ∈ E.source := hd.mem_toOpenPartialHomeomorph_source de (by simp)
  have hr : radial k t ∈ E.target := E.map_source ht
  have hc : ContinuousAt E.symm (radial k t) := E.symm.continuousAt hr
  have hl : E.symm (radial k t) = t := E.left_inv ht
  refine ⟨E.symm,?_,?_⟩
  · filter_upwards [E.open_source.eventually_mem ht] with y hy
    exact E.left_inv hy
  have hy : ∀ᶠ y in 𝓝 (E.symm (radial k t)), (ContDiffAt ℝ ∞ h y ∧
      ContDiffAt ℝ ∞ k y) ∧ 0 < disc (fderiv ℝ k y) y := by
    rw [hl]
    exact hs.and (nearby k hk hp)
  filter_upwards [E.open_target.eventually_mem hr,hc.eventually hy] with r hrt hy'
  rcases hy' with ⟨⟨hs₁,hs₂⟩,hp'⟩
  obtain ⟨e',de'⟩ := nonsingular k hs₂ hp'
  have hb : ContDiffAt ℝ ∞ E.symm r :=
    E.contDiffAt_symm hrt de' (radial_smooth k hs₂)
  have he : radial k (E.symm r) = r := E.right_inv hrt
  have hc' (i : Fin 2) := correspondence k (E.symm r) i
  simp only [he] at hc'
  refine ⟨he,hb,(potential_smooth h k hs₁ hs₂).comp r hb,hc',?_,?_,fun i => Real.exp_pos _⟩
  · intro hr'
    have hpos (i : Fin 2) := (hc' i).2.1.mp (hr' i)
    simpa only [he,Function.comp_apply] using cancellation h k (E.symm r) hpos
  · intro dh
    apply lifted_derivative h k E.symm _ dh hs₂ hb
    filter_upwards [E.open_target.eventually_mem hrt] with r' hr'
    exact E.right_inv hr'

/-- When the local gradient identity holds in a neighborhood, the extension has
strictly positive coordinate derivatives throughout a neighborhood as well. -/
theorem smooth_extension (t : Plane)
    (hs : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ h y ∧ ContDiffAt ℝ ∞ k y ∧
      HasFDerivAt h (cot (k y)) y)
    (hp : 0 < disc (fderiv ℝ k t) t) :
    ∃ b : Plane → Plane,
      (∀ᶠ y in 𝓝 t, b (radial k y) = y) ∧
      ∀ᶠ r in 𝓝 (radial k t),
        radial k (b r) = r ∧
        ContDiffAt ℝ ∞ b r ∧ ContDiffAt ℝ ∞ (potential h k ∘ b) r ∧
        (∀ i, (0 ≤ r i ↔ 0 ≤ b r i) ∧ (0 < r i ↔ 0 < b r i) ∧ (r i = 0 ↔ b r i = 0)) ∧
        ((∀ i, 0 < r i) → (potential h k ∘ b) r =
          dot (fun i => Real.log (r i)) (b r) - (entropy2 (b r) + h (b r))) ∧
        HasFDerivAt (potential h k ∘ b) (cot (weights k (b r))) r ∧
        (∀ i, 0 < weights k (b r) i) := by
  obtain ⟨b,hb,hb'⟩ := local_extension h k t
    (hs.mono fun _ hy => ⟨hy.1,hy.2.1⟩) hp
  have hc := hb'.self_of_nhds.2.1.continuousAt
  have hbs : ∀ᶠ y in 𝓝 (b (radial k t)), HasFDerivAt h (cot (k y)) y := by
    rw [hb.self_of_nhds]
    exact hs.mono fun _ hy => hy.2.2
  refine ⟨b,hb,?_⟩
  filter_upwards [hb',hc.eventually hbs] with r hr hd
  rcases hr with ⟨he,hf,hg,hq,hl,hv,hw⟩
  exact ⟨he,hf,hg,hq,hl,hv hd,hw⟩

end PolarVolumes.Transverse.Label.Corner
end

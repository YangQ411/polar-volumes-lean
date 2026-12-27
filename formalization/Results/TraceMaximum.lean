import Results.WeightedPath
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Filter Set Topology
open scoped ContDiff
variable {g φ ψ : Plane → ℝ} {x : Plane}

theorem second_nonpos {f : ℝ → ℝ} (hc : ContinuousAt f 0) (h : IsLocalMax f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hm := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f t ≤ f 0 from h, show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hm]
      with t ht ht' using le_antisymm ht ht'
  have hd : deriv f =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr e] with t ht
    have h₁ : f =ᶠ[𝓝 t] fun _ => f 0 := ht
    simpa using h₁.deriv_eq
  rw [hd.deriv_eq,deriv_const] at hpos
  exact lt_irrefl _ hpos

theorem Q_snd (h : ContDiff ℝ ∞ g) (x v : Plane) :
    Q g x v = fderiv ℝ (fderiv ℝ g) x v v := by
  have hd := (h.contDiffAt (x := x)).fderiv_right (m:=1) (by simp) |>.differentiableAt (by simp)
  have he (a b : I) : Hess g x a b = fderiv ℝ (fderiv ℝ g) x (e b) (e a) := by
    unfold Hess D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e a) x)).fderiv]
    simp
  have dec : v = ∑ i, v i • e i := by ext j; simp [e,Pi.single_apply]
  conv_rhs => rw [dec]
  simp only [Q,he,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Q_nonpos (h : ContDiff ℝ ∞ g) (hm : ∀ y, g y ≤ g x) (v : Plane) :
    Q g x v ≤ 0 := by
  let line := fun t : ℝ => x + t • v
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h₀ : line 0 = x := by simp [line]
  have hc := h.differentiable (by simp)
  have hv : deriv (g ∘ line) = fun t => fderiv ℝ g (line t) v := by
    funext t
    exact ((hc _).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hmax : IsLocalMax (g ∘ line) 0 :=
    Eventually.of_forall fun t => by simpa [h₀] using hm (line t)
  have hs := second_nonpos (h.continuous.continuousAt.comp (hl 0).continuousAt) hmax
  have hd := (h.fderiv_right (m:=1) (by simp)).differentiable (by simp)
  have eq := (((hd (line 0)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v (line 0))).comp_hasDerivAt 0 (hl 0)).deriv
  rw [hv] at hs
  rw [Q_snd h]
  simp only [Function.comp_def,h₀,ContinuousLinearMap.comp_apply,
    add_apply,ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add] at eq
  rw [eq] at hs
  exact hs

theorem lap_nonpos (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (hg : ContDiff ℝ ∞ g) (hm : ∀ y, g y ≤ g x) : lap φ g x ≤ 0 := by
  obtain ⟨ha,hd⟩ := positive_det hφ hp x
  have h₀ := Q_nonpos hg hm ![1,0]
  have h₁ := Q_nonpos hg hm ![-Hess φ x 0 1,Hess φ x 0 0]
  have hs : Hess g x 1 0 = Hess g x 0 1 := commute hg x 0 1
  simp only [Q,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hs,
    zero_mul,mul_zero,add_zero,one_mul,mul_one] at h₀ h₁
  apply div_nonpos_of_nonpos_of_nonneg _ hd.le
  apply nonpos_of_mul_nonpos_right _ ha
  linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hd.le h₀]

#print axioms lap_nonpos
end PolarVolumes.Gap.Trace
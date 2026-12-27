import Results.TracePath
import Results.FanResidual

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Set Transverse Transverse.Input
open scoped Matrix
variable {K : Set Plane} {f g : Plane → ℝ} {p q : Plane → Plane} {a b c : ℝ}

theorem primal_Q (A : Primal K f q) (x d : Plane) :
    Q f x d = dot (fderiv ℝ q x d) d := by
  have e₁ (i : I) : D i f = fun t => q t i := by
    funext t
    rw [D,(A.grad t).fderiv]
    fin_cases i <;> simp [cot_apply,dot,e]
  have e₂ : hm f x = LinearMap.toMatrix' (fderiv ℝ q x).toLinearMap := by
    ext i j
    change Hess f x i j = fderiv ℝ q x (e j) i
    rw [Hess,e₁]
    unfold D
    exact DFunLike.congr_fun
      ((hasFDerivAt_apply (𝕜 := ℝ) i (q x)).comp x (A.jac x).hasFDerivAt).fderiv _
  change d ⬝ᵥ (hm f x *ᵥ d) = _
  rw [e₂, LinearMap.toMatrix'_mulVec,dotProduct_comm]
  simp only [dotProduct,Fin.sum_univ_two,dot]
  rfl

theorem ray_D (A : Primal K f q) (x d : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • d)) (dot (q (x + s • d)) d) s := by
  have h : HasDerivAt (fun t : ℝ => x + t • d) d s := by
    simpa using ((hasDerivAt_id' s).smul_const d).const_add x
  exact (A.grad _).comp_hasDerivAt s h

theorem ray_DD (A : Primal K f q) (x d : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ => dot (q (x + t • d)) d) (Q f (x + s • d) d) s := by
  have h : HasDerivAt (fun t : ℝ => x + t • d) d s := by
    simpa using ((hasDerivAt_id' s).smul_const d).const_add x
  have hp := (A.jac _).hasFDerivAt.comp_hasDerivAt s h
  rw [primal_Q A]
  simpa only [Function.comp_def,cot_apply,dot,mul_comm] using
    ((cot d).hasFDerivAt.comp_hasDerivAt s hp)

theorem ray_support (A : Primal K f q) (B : Primal K g p)
    (h : ∀ x d, b*Q g x d ≤ a*Q f x d)
    (x d : Plane) {t : ℝ} (ht : 0 < t) :
    t * (a*dot (q x) d - b*dot (p x) d) ≤
      (a*f (x + t • d) - b*g (x + t • d)) - (a*f x - b*g x) := by
  let F := fun s : ℝ => a*f (x + s • d) - b*g (x + s • d)
  let V := fun s : ℝ => a*dot (q (x + s • d)) d - b*dot (p (x + s • d)) d
  have dF (s : ℝ) : HasDerivAt F (V s) s :=
    ((ray_D A x d s).const_mul a).sub ((ray_D B x d s).const_mul b)
  have dV (s : ℝ) : HasDerivAt V (a*Q f (x + s • d) d - b*Q g (x + s • d) d) s :=
    ((ray_DD A x d s).const_mul a).sub ((ray_DD B x d s).const_mul b)
  have hm : Monotone V := monotone_of_deriv_nonneg
    (fun s => (dV s).differentiableAt) (fun s => by rw [(dV s).deriv]; exact sub_nonneg.mpr (h _ _))
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F V ht
    (show Continuous F from continuous_iff_continuousAt.mpr
      fun s => (dF s).continuousAt).continuousOn (fun s _ => dF s)
  have hh := (hm hs.1.le).trans_eq he
  rw [sub_zero,le_div_iff₀ ht,mul_comm] at hh
  simpa only [F,V,zero_smul,add_zero] using hh

#print axioms ray_support
end PolarVolumes.Gap.Trace
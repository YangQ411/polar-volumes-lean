import Results.Ellipticity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set
open scoped ContDiff
abbrev I := Fin 2
def e (i : I) : Plane := Pi.single i 1
def D (i : I) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x (e i)
def Hess (f : Plane → ℝ) (x : Plane) (i j : I) := D j (D i f) x
def Q (f : Plane → ℝ) (x v : Plane) :=
  ∑ i, v i * ∑ j, Hess f x i j * v j
def Positive (f : Plane → ℝ) := ∀ x v, v ≠ 0 → 0 < Q f x v

variable {f g : Plane → ℝ} {x : Plane}

lemma D_smooth {n : WithTop ℕ∞} (h : ContDiff ℝ (n+1) f) (i : I) : ContDiff ℝ n (D i f) :=
  (h.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma D_diff (h : ContDiff ℝ ∞ f) (i : I) : Differentiable ℝ (D i f) :=
  (D_smooth (n := 1) (h.of_le (by simp)) i).differentiable (by simp)

lemma commute (h : ContDiff ℝ ∞ f) (x : Plane) (i j : I) :
    D i (D j f) x = D j (D i f) x := by
  have hd := (h.contDiffAt (x := x)).fderiv_right (m:=1) (by simp) |>.differentiableAt (by simp)
  have he (a b : I) : D a (D b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    unfold D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (e b) x)).fderiv]
    simp
  rw [he,he]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

lemma diff_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x => f x * g x) := hf.mul hg

lemma diff_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x => f x + g x) := hf.add hg

lemma diff_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun x => f x - g x) := hf.sub hg

lemma d_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : I) (x : Plane) :
    D i (fun x => f x - g x) x = D i f x - D i g x := by
  rw [D,fderiv_fun_sub (hf x) (hg x)]
  rfl

lemma d_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : I) (x : Plane) :
    D i (fun x => f x + g x) x = D i f x + D i g x := by
  rw [D,fderiv_fun_add (hf x) (hg x)]
  rfl

lemma d_mul (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : I) (x : Plane) :
    D i (fun x => f x * g x) x = D i f x * g x + f x * D i g x := by
  rw [D,fderiv_fun_mul (hf x) (hg x)]
  simp [D]
  ring

lemma d_const (hf : Differentiable ℝ f) (c : ℝ) (i : I) (x : Plane) :
    D i (fun x => c * f x) x = c * D i f x := by
  rw [d_mul (differentiable_const _) hf]
  simp [D]

abbrev VF := I → Plane → ℝ
def val (V : VF) (x : Plane) : Plane := fun i => V i x
def action (f : Plane → ℝ) (V : VF) (i : I) (x : Plane) :=
  Hess f x i 0 * V 0 x + Hess f x i 1 * V 1 x
def squareTrace (V : VF) (x : Plane) :=
  (D 0 (V 0) x)^2 + (D 1 (V 1) x)^2 + 2 * D 1 (V 0) x * D 0 (V 1) x
def Smooth (V : VF) := ∀ i, ContDiff ℝ ∞ (V i)

variable {V : VF} {φ k : Plane → ℝ}

lemma positive_det (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (x : Plane) :
    0 < Hess φ x 0 0 ∧
    0 < Hess φ x 0 0 * Hess φ x 1 1 - (Hess φ x 0 1)^2 := by
  have h : 0 < Hess φ x 0 0 := by
    simpa [Q,Fin.sum_univ_two] using hp x ![1,0]
      (fun he => by have := congrFun he 0; simp at this)
  have hc : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  refine ⟨h,?_⟩
  have hd := hp x ![-Hess φ x 0 1,Hess φ x 0 0]
    (fun he => h.ne' (congrFun he 1))
  simp [Q,Fin.sum_univ_two,hc] at hd
  apply pos_of_mul_pos_right _ h.le
  linarith

lemma D_inf (h : ContDiff ℝ ∞ f) (i : I) : ContDiff ℝ ∞ (D i f) :=
  D_smooth (n:=∞) (by simpa using h) i

lemma hess_diff (h : ContDiff ℝ ∞ f) (i j : I) :
    Differentiable ℝ (fun x => Hess f x i j) := D_diff (D_inf h i) j

lemma d_action (h : ContDiff ℝ ∞ φ) (hv : Smooth V) (i j : I) (x : Plane) :
    D i (action φ V j) x =
      D i (D 0 (D j φ)) x * V 0 x + Hess φ x j 0 * D i (V 0) x +
      (D i (D 1 (D j φ)) x * V 1 x + Hess φ x j 1 * D i (V 1) x) := by
  have dv (t : I) := (hv t).differentiable (by simp)
  unfold action
  rw [d_add (diff_mul (hess_diff h j 0) (dv 0)) (diff_mul (hess_diff h j 1) (dv 1)),
    d_mul (hess_diff h j 0) (dv 0),d_mul (hess_diff h j 1) (dv 1)]
  rfl

theorem trace_nonneg (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (hk : ContDiff ℝ ∞ k)
    (hv : Smooth V) (he : ∀ i, D i k = action φ V i) (x : Plane) :
    0 ≤ squareTrace V x := by
  have h := commute hk x 1 0
  rw [he,he,d_action hφ hv,d_action hφ hv] at h
  have sym (i : I) : D 1 (D i (D 0 φ)) x = D 0 (D i (D 1 φ)) x := by
    rw [commute (D_inf hφ 0),show D 1 (D 0 φ) = D 0 (D 1 φ) from
      funext fun y => commute hφ y _ _,commute (D_inf hφ 1) x i 0]
  rw [sym 0,sym 1,show Hess φ x 1 0 = Hess φ x 0 1 from commute hφ x _ _] at h
  obtain ⟨ha,hd⟩ := positive_det hφ hp x
  let a := Hess φ x 0 0
  let b := Hess φ x 0 1
  let d := Hess φ x 1 1
  let p := D 0 (V 0) x
  let q := D 1 (V 0) x
  let r := D 0 (V 1) x
  let s := D 1 (V 1) x
  have hh : a*q+b*s = b*p+d*r := by dsimp [a,b,d,p,q,r,s]; linarith
  have hr : 0 ≤ (a*p+b*r)^2 + (a*s-b*r)^2 + 2*(a*d-b^2)*r^2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hd.le) (sq_nonneg _))
  have heq : a^2 * (p^2+s^2+2*q*r) = (a*p+b*r)^2 + (a*s-b*r)^2 + 2*(a*d-b^2)*r^2 := by
    linear_combination 2*a*r*hh
  exact nonneg_of_mul_nonneg_right (heq.symm ▸ hr : 0 ≤ a^2 * (p^2+s^2+2*q*r)) (sq_pos_of_pos ha)

end PolarVolumes.Gap
end
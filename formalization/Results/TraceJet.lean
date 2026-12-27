import Results.WeightedPath
noncomputable section
namespace PolarVolumes.RealTrace
open Area Gap Filter Topology
open scoped ContDiff

variable {x : Plane} {i : I} {f g : Plane → ℝ} {a b c d e w : ℝ}


structure Jet (x : Plane) (i : I) (f : Plane → ℝ) (a b c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  zeroth : f x = a
  first : D i f x = b
  second : D i (D i f) x = c

lemma jet_self (hf : ContDiff ℝ ∞ f) (x : Plane) (i : I) :
    Jet x i f (f x) (D i f x) (D i (D i f) x) := ⟨hf,rfl,rfl,rfl⟩

lemma Jet.add (hf : Jet x i f a b c) (hg : Jet x i g d e w) :
    Jet x i (fun y => f y + g y) (a+d) (b+e) (c+w) := by
  have h := hf.smooth.differentiable (by simp)
  have k := hg.smooth.differentiable (by simp)
  refine ⟨hf.smooth.add hg.smooth,by rw [hf.zeroth,hg.zeroth],?_,?_⟩
  · rw [d_add h k,hf.first,hg.first]
  rw [show D i (fun y => f y + g y) = fun y => D i f y + D i g y from funext (d_add h k i),
    d_add (D_diff hf.smooth i) (D_diff hg.smooth i),hf.second,hg.second]

lemma Jet.sub (hf : Jet x i f a b c) (hg : Jet x i g d e w) :
    Jet x i (fun y => f y - g y) (a-d) (b-e) (c-w) := by
  have h := hf.smooth.differentiable (by simp)
  have k := hg.smooth.differentiable (by simp)
  refine ⟨hf.smooth.sub hg.smooth,by rw [hf.zeroth,hg.zeroth],?_,?_⟩
  · rw [d_sub h k,hf.first,hg.first]
  rw [show D i (fun y => f y - g y) = fun y => D i f y - D i g y from funext (d_sub h k i),
    d_sub (D_diff hf.smooth i) (D_diff hg.smooth i),hf.second,hg.second]

lemma Jet.mul (hf : Jet x i f a b c) (hg : Jet x i g d e w) :
    Jet x i (fun y => f y * g y) (a*d) (b*d+a*e) (c*d+2*b*e+a*w) := by
  have h := hf.smooth.differentiable (by simp)
  have k := hg.smooth.differentiable (by simp)
  have u := D_diff hf.smooth i
  have v := D_diff hg.smooth i
  refine ⟨hf.smooth.mul hg.smooth,by rw [hf.zeroth,hg.zeroth],?_,?_⟩
  · rw [d_mul h k,hf.first,hg.first,hf.zeroth,hg.zeroth]
  rw [show D i (fun y => f y * g y) = fun y => D i f y * g y + f y * D i g y from funext (d_mul h k i),
    d_add (diff_mul u k) (diff_mul h v),d_mul u k,d_mul h v,hf.second,hg.second,hf.first,hg.first,
    hf.zeroth,hg.zeroth]
  ring

lemma Jet.scale (hf : Jet x i f a b c) (s : ℝ) :
    Jet x i (fun y => s * f y) (s*a) (s*b) (s*c) := by
  have h := hf.smooth.differentiable (by simp)
  refine ⟨contDiff_const.mul hf.smooth,by rw [hf.zeroth],?_,?_⟩
  · rw [d_const h,hf.first]
  rw [show D i (fun y => s * f y) = fun y => s * D i f y from funext (d_const h s i),
    d_const (D_diff hf.smooth i),hf.second]

lemma Jet.log_second (hf : Jet x i f a b c) (ha : a ≠ 0) :
    Hess (fun y => Real.log (f y)) x i i = (c-b^2/a)/a := by
  have h : f x ≠ 0 := hf.zeroth.symm ▸ ha
  have hl : ContDiffAt ℝ 2 (fun y => Real.log (f y)) x :=
    ((hf.smooth.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.log h)
  have hd : DifferentiableAt ℝ (D i (fun y => Real.log (f y))) x :=
    ((hl.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have v : (fun y => D i (fun z => Real.log (f z)) y * f y) =ᶠ[𝓝 x] D i f := by
    filter_upwards [hf.smooth.continuous.continuousAt.eventually_ne h] with y hy
    unfold D
    rw [(((hf.smooth.differentiable (by simp) y).hasFDerivAt).log hy).fderiv]
    simp only [smul_apply,smul_eq_mul]
    field_simp
  have v0 := v.eq_of_nhds
  have v1 := congrArg (fun l : Plane →L[ℝ] ℝ => l (Gap.e i)) (v.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_mul hd (hf.smooth.differentiable (by simp) x)] at v1
  simp only [add_apply,smul_apply,smul_eq_mul] at v1
  have u : D i (fun y => Real.log (f y)) x * a = b := by rw [← hf.zeroth,← hf.first]; exact v0
  have u' : D i (fun y => Real.log (f y)) x = b/a := (eq_div_iff ha).mpr u
  change D i (D i (fun y => Real.log (f y))) x = _
  have de (k : Plane → ℝ) : fderiv ℝ k x (Gap.e i) = D i k x := rfl
  simp only [de,hf.first,hf.second,hf.zeroth,u'] at v1
  apply (eq_div_iff ha).mpr
  rw [sq, mul_div_assoc]
  linarith

lemma Jet.quotient (hf : Jet x i f a b c) (hg : Jet x i g 1 e w)
    (hn : ∀ y, g y ≠ 0) :
    Jet x i (fun y => f y / g y) a (b-a*e) (c-2*(b-a*e)*e-a*w) := by
  have hs : ContDiff ℝ ∞ (fun y => f y / g y) := hf.smooth.div hg.smooth hn
  have ht := (jet_self hs x i).mul hg
  have eq : (fun y => f y / g y * g y) = f := funext fun y => div_mul_cancel₀ _ (hn y)
  have hz : f x / g x = a := by rw [hf.zeroth,hg.zeroth,div_one]
  have h1 := ht.first
  have h2 := ht.second
  rw [eq,hf.first,hz] at h1
  rw [eq,hf.second,hz] at h2
  refine ⟨hs,hz,by linarith,?_⟩
  linear_combination - h2 + 2 * e * h1

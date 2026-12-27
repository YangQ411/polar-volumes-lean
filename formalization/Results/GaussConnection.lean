import Results.RadialTrace
import Results.EulerCurvature

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} (A : W →L[ℂ] W)

def rat (f : W → ℝ) (t y : W) : ℝ := fderiv ℝ f t y / (2 * f t)
def proj (f : W → ℝ) (A : W →L[ℂ] W) (t y : W) : W := y - rat f t y • A t
def along (f : W → ℝ) (x : W) (V : W → W) (t : W) : W :=
  fderiv ℝ V t x + Christoffel (matrix f) t x (V t)
def induced (f : W → ℝ) (A : W →L[ℂ] W) (x : W) (V : W → W) (t : W) :=
  proj f A t (along f x V t)
def test (f : W → ℝ) (A : W →L[ℂ] W) (y t : W) := proj f A t y

theorem rat_diff (hf : ContDiffAt ℝ 4 f z) (hz : 2 * f z ≠ 0)
    {V : W → W} (hv : DifferentiableAt ℝ V z) :
    DifferentiableAt ℝ (fun t => rat f t (V t)) z := by
  have ha := ((hf.fderiv_right (m:=3) (by norm_num)).differentiableAt (by simp)).clm_apply hv
  have hb : DifferentiableAt ℝ (fun t => 2*f t) z := (hf.differentiableAt (by norm_num)).const_mul _
  simp only [rat,div_eq_mul_inv]
  exact ha.mul (hb.inv hz)

theorem test_diff (hf : ContDiffAt ℝ 4 f z) (hz : 2 * f z ≠ 0) (w : W) :
    DifferentiableAt ℝ (test f A w) z :=
  (differentiableAt_const w).sub ((rat_diff hf hz (differentiableAt_const w)).smul
    (A.restrictScalars ℝ).differentiableAt)

theorem rat_deriv (hf : ContDiffAt ℝ 4 f z) (hz : 2 * f z = 1)
    {w : W} (hw : fderiv ℝ f z w = 0) (x : W) :
    fderiv ℝ (fun t => rat f t w) z x = H f z x w := by
  have ha := ((hf.fderiv_right (m:=3) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w z)
  have hb : DifferentiableAt ℝ (fun t => 2*f t) z := (hf.differentiableAt (by norm_num)).const_mul _
  have hc := ha.fun_mul (hb.inv (hz.trans_ne one_ne_zero)).hasFDerivAt
  simp only [rat,div_eq_mul_inv]
  erw [hc.fderiv]
  simp [hw,hz,H]

def projection (f : W → ℝ) (A : W →L[ℂ] W) (z : W) : W →ₗ[ℝ] W where
  toFun := proj f A z
  map_add' := by
    intro x y
    simp [proj,rat,add_div,add_smul]
    abel
  map_smul' := by
    intro r x
    simp [proj,rat,mul_div_assoc,smul_sub,smul_smul]

theorem project_tangent {w : W} (hw : fderiv ℝ f z w = 0) : proj f A z w = w := by
  simp [proj,rat,hw]

theorem christ_sub_smul (x y v : W) (s : ℝ) :
    Christoffel (matrix f) z x (y-s • v) =
      Christoffel (matrix f) z x y - s • Christoffel (matrix f) z x v := by
  simp only [Christoffel,Matrix.mulVec_sub,Matrix.mulVec_smul]

theorem along_projection (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hz : 2 * f z ≠ 0) {V : W → W} (hv : DifferentiableAt ℝ V z) (x : W) :
    along f x (fun t => proj f A t (V t)) z =
      along f x V z - fderiv ℝ (fun t => rat f t (V t)) z x • A z -
        rat f z (V z) • x := by
  let b := fun t => rat f t (V t)
  have hb : DifferentiableAt ℝ b z := rat_diff hf hz hv
  have h := hv.hasFDerivAt.fun_sub (hb.hasFDerivAt.smul (A.restrictScalars ℝ).hasFDerivAt)
  unfold along proj
  erw [h.fderiv]
  rw [christ_sub_smul]
  simp only [sub_apply,add_apply,ContinuousLinearMap.smulRight_apply,smul_apply]
  have hd : A x + Christoffel (matrix f) z x (A z) = x := euler_derivative A hf hp he x
  change (fderiv ℝ V z x - (b z • A x + fderiv ℝ b z x • A z)) +
    (Christoffel (matrix f) z x (V z) - b z • Christoffel (matrix f) z x (A z)) = _
  rw [show Christoffel (matrix f) z x (A z) = x - A x from eq_sub_of_add_eq' hd,smul_sub]
  unfold b
  abel

theorem along_linear (x v : W) (r : ℝ) :
    Christoffel (matrix f) z x (r • v) = r • Christoffel (matrix f) z x v :=
  Matrix.mulVec_smul _ _ _

theorem proj_normal (hr : fderiv ℝ f z (A z) = 2 * f z) (hz : 2 * f z ≠ 0) :
    projection f A z (A z) = 0 := by
  change A z - _ = 0
  simp [rat,hr,hz]

theorem induced_proj (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : fderiv ℝ f z (A z) = 2 * f z) (hz : 2*f z ≠ 0)
    {V : W → W} (hv : DifferentiableAt ℝ V z) (x : W) :
    induced f A x (fun t => proj f A t (V t)) z =
      projection f A z (along f x V z) - rat f z (V z) • projection f A z x := by
  change projection f A z (along f x _ z) = _
  rw [along_projection A hf hp he hz hv,map_sub,map_sub,map_smul,map_smul,
    proj_normal A hr hz,smul_zero,sub_zero]

theorem induced_test (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : fderiv ℝ f z (A z) = 2 * f z) (hz : 2*f z ≠ 0) (y w : W) :
    induced f A y (test f A w) z = proj f A z (Christoffel (matrix f) z y w) -
      rat f z w • test f A y z := by
  have h := induced_proj A hf hp he hr hz (differentiableAt_const w) y
  simp [along] at h
  exact h

theorem along_sub_smul {V Y : W → W} {r : W → ℝ}
    (hV : DifferentiableAt ℝ V z) (hY : DifferentiableAt ℝ Y z)
    (hr : DifferentiableAt ℝ r z) (h₀ : r z = 0) (x : W) :
    along f x (fun t => V t - r t • Y t) z =
      along f x V z - fderiv ℝ r z x • Y z := by
  have hd := hV.hasFDerivAt.fun_sub (hr.hasFDerivAt.smul hY.hasFDerivAt)
  unfold along
  erw [hd.fderiv]
  simp only [h₀,zero_smul,sub_zero,zero_add,sub_apply,ContinuousLinearMap.smulRight_apply]
  abel

variable (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (A t) = 2 * f t) (hz : 2 * f z = 1)
include hf hp he hr hz

theorem induced_twice {x y w : W}
    (hx : fderiv ℝ f z x = 0) (hy : fderiv ℝ f z y = 0) (hw : fderiv ℝ f z w = 0) :
    induced f A x (induced f A y (test f A w)) z =
      projection f A z (realCov x (matrix f) (realCov y (matrix f) (fun _ => w)) z) -
        fderiv ℝ f z (Christoffel (matrix f) z y w) • x - H f z x w • y := by
  have ht := hf.self_of_nhds
  have hu := hp.self_of_nhds
  have h₀ := hz.trans_ne one_ne_zero
  have hn : ∀ᶠ t in 𝓝 z, 2 * f t ≠ 0 :=
    (continuousAt_const.mul (ht.continuousAt)).eventually_ne h₀
  let C := fun t => Christoffel (matrix f) t y w
  let D := fun t => proj f A t (C t)
  have hd : DifferentiableAt ℝ C z := christoffel_diff ht hu _ _
  have hD : DifferentiableAt ℝ D z := hd.sub
    ((rat_diff ht h₀ hd).smul (A.restrictScalars ℝ).differentiableAt)
  have heq : induced f A y (test f A w) =ᶠ[𝓝 z]
      fun t => D t - rat f t w • test f A y t := by
    filter_upwards [hf,hp,eventually_eventually_nhds.mpr he,hr,hn] with t a b d g k
    exact induced_test A a b d g k y w
  have hv : along f x (induced f A y (test f A w)) z =
      along f x D z - H f z x w • y := by
    have he' : along f x (induced f A y (test f A w)) z =
        along f x (fun t => D t - rat f t w • test f A y t) z := by
      rw [along,along,heq.eq_of_nhds,heq.fderiv_eq]
    rw [he',along_sub_smul hD (test_diff A ht h₀ y)
      (rat_diff ht h₀ (differentiableAt_const w)) (by simp [rat,hw]),
      rat_deriv ht hz hw, test,project_tangent A hy]
  have hx' : projection f A z x = x := project_tangent A hx
  have hy' : projection f A z y = y := project_tangent A hy
  have hv' : projection f A z (along f x D z) =
      projection f A z (along f x C z) - rat f z (C z) • projection f A z x :=
    induced_proj A ht hu he hr.self_of_nhds h₀ hd x
  change projection f A z (along f x _ z) = _
  rw [hv,map_sub,map_smul,hy',hv',hx',constant_twice ht hu,rat,hz,div_one]
  rfl

theorem gauss {x y w : W}
    (hx : fderiv ℝ f z x = 0) (hy : fderiv ℝ f z y = 0) (hw : fderiv ℝ f z w = 0) :
    induced f A x (induced f A y (test f A w)) z -
      induced f A y (induced f A x (test f A w)) z =
      curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y w x +
        normalizedMetric f z y w • x - normalizedMetric f z x w • y := by
  have ht : projection f A z
      (curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y w x) =
      curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y w x :=
    project_tangent A (radial_slot A hf hp he x y w)
  rw [induced_twice A hf hp he hr hz hx hy hw,induced_twice A hf hp he hr hz hy hx hw,
    hess_cov A hf hp he x w,hess_cov A hf hp he y w,← ht,← real_commutator,map_sub,
    add_smul,add_smul]
  abel

#print axioms gauss
end PolarVolumes.Analytic.Levi.Kaehler

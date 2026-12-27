import Results.GaussAtlas

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} (A : W →L[ℂ] W)

def fieldDerivative (f : W → ℝ) (A : W →L[ℂ] W) (X V : W → W) (t : W) :=
  induced f A (X t) V t

theorem test_at {x : W} (hx : fderiv ℝ f z x = 0) : test f A x z = x :=
  project_tangent A hx

theorem test_tangent (hr : fderiv ℝ f z (A z) = 2*f z) (hn : 2*f z ≠ 0) (x : W) :
    fderiv ℝ f z (test f A x z) = 0 := by
  rw [test,proj,map_sub,map_smul,hr,smul_eq_mul,rat,div_mul_cancel₀ _ hn,sub_self]

theorem test_velocity (hf : ContDiffAt ℝ 4 f z) (hz : 2*f z = 1)
    {y : W} (hy : fderiv ℝ f z y = 0) (x : W) :
    fderiv ℝ (test f A y) z x = -(H f z x y • A z) := by
  have h := (hasFDerivAt_const y z).fun_sub
    ((rat_diff hf (hz.trans_ne one_ne_zero) (differentiableAt_const y)).hasFDerivAt.smul
      (A.restrictScalars ℝ).hasFDerivAt)
  unfold test proj
  erw [h.fderiv]
  simp only [sub_apply,zero_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    rat_deriv hf hz hy]
  simp [rat,hy]

theorem test_bracket (hf : ContDiffAt ℝ 4 f z) (hz : 2*f z = 1)
    {x y : W} (hx : fderiv ℝ f z x = 0) (hy : fderiv ℝ f z y = 0) :
    fderiv ℝ (test f A y) z (test f A x z) - fderiv ℝ (test f A x) z (test f A y z) = 0 := by
  rw [test_at A hx,test_at A hy,test_velocity A hf hz hy,test_velocity A hf hz hx,H,H,
    (hf.isSymmSndFDerivAt (by norm_num)).eq x y,sub_self]

theorem test_field (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : fderiv ℝ f z (A z) = 2*f z) (hz : 2*f z ≠ 0) (y w : W) :
    fieldDerivative f A (test f A y) (test f A w) z =
      induced f A y (test f A w) z - rat f z y • test f A (w - A w) z := by
  have h₃ : ContDiffAt ℝ 3 f z := hf.of_le (by norm_num)
  let P := projection f A z
  have hh : Christoffel (matrix f) z (test f A y z) w =
      Christoffel (matrix f) z y w - rat f z y • (w - A w) := by
    rw [real_torsion_free h₃,test,proj,christ_sub_smul,real_torsion_free h₃ w y,
      show Christoffel (matrix f) z w (A z) = w - A w from eq_sub_of_add_eq'
        (euler_derivative A hf hp he w)]
  have ht : test f A (test f A y z) z = test f A y z :=
    test_at A (test_tangent A hr hz y)
  rw [fieldDerivative,induced_test A hf hp he hr hz,induced_test A hf hp he hr hz,ht,hh]
  change P (_ - _ • _) - _ = P _ - _ - rat f z y • P _
  rw [map_sub,map_smul]
  abel

variable (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (A t) = 2 * f t) (hz : 2 * f z = 1)
include hf hp he hr hz

theorem test_field_diff (y w : W) : DifferentiableAt ℝ (induced f A y (test f A w)) z := by
  let C := fun t => Christoffel (matrix f) t y w
  let D := fun t => proj f A t (C t)
  have hn := hz.trans_ne one_ne_zero
  have ht := hf.self_of_nhds
  have hd : DifferentiableAt ℝ C z := christoffel_diff ht hp.self_of_nhds _ _
  have hD : DifferentiableAt ℝ D z := hd.sub
    ((rat_diff ht hn hd).smul (A.restrictScalars ℝ).differentiableAt)
  have hn' : ∀ᶠ t in 𝓝 z, 2 * f t ≠ 0 :=
    (continuousAt_const.mul ht.continuousAt).eventually_ne hn
  apply (hD.sub ((rat_diff ht hn (differentiableAt_const w)).smul (test_diff A ht hn y))).congr_of_eventuallyEq
  filter_upwards [hf,hp,eventually_eventually_nhds.mpr he,hr,hn'] with t a b d g k
  exact induced_test A a b d g k y w

theorem test_twice {x y w : W} (hx : fderiv ℝ f z x = 0) (hy : fderiv ℝ f z y = 0) :
    fieldDerivative f A (test f A x) (fieldDerivative f A (test f A y) (test f A w)) z =
      induced f A x (induced f A y (test f A w)) z -
        H f z x y • projection f A z (test f A (w - A w) z) := by
  have hn := hz.trans_ne one_ne_zero
  have ht := hf.self_of_nhds
  have hn' : ∀ᶠ t in 𝓝 z, 2 * f t ≠ 0 :=
    (continuousAt_const.mul ht.continuousAt).eventually_ne hn
  have heq : fieldDerivative f A (test f A y) (test f A w) =ᶠ[𝓝 z]
      fun t => induced f A y (test f A w) t - rat f t y • test f A (w - A w) t := by
    filter_upwards [hf,hp,eventually_eventually_nhds.mpr he,hr,hn'] with t a b d g k
    exact test_field A a b d g k y w
  rw [fieldDerivative,test_at A hx]
  change projection f A z (along f x _ z) = _
  have he' : along f x (fieldDerivative f A (test f A y) (test f A w)) z =
      along f x (fun t => induced f A y (test f A w) t - rat f t y • test f A (w - A w) t) z := by
    rw [along,along,heq.eq_of_nhds,heq.fderiv_eq]
  rw [he',along_sub_smul (test_field_diff A hf hp he hr hz y w) (test_diff A ht hn _)
    (rat_diff ht hn (differentiableAt_const y)) (by simp [rat,hy]),
    rat_deriv ht hz hy,map_sub,map_smul]
  rfl


theorem test_commutator {x y : W}
    (hx : fderiv ℝ f z x = 0) (hy : fderiv ℝ f z y = 0) (w : W) :
    fieldDerivative f A (test f A x) (fieldDerivative f A (test f A y) (test f A w)) z -
    fieldDerivative f A (test f A y) (fieldDerivative f A (test f A x) (test f A w)) z =
    induced f A x (induced f A y (test f A w)) z -
    induced f A y (induced f A x (test f A w)) z := by
  rw [test_twice A hf hp he hr hz hx hy,test_twice A hf hp he hr hz hy hx,
    H,H,(hf.self_of_nhds.isSymmSndFDerivAt (by norm_num)).eq x y,sub_sub_sub_cancel_right]

def TangentEinstein (f : W → ℝ) (A : W →L[ℂ] W) (z : W) : Prop :=
  ∀ y w : tangent f z, ∃ B : tangent f z →ₗ[ℝ] tangent f z,
    (∀ x : tangent f z, let X := test f A x.val; let Y := test f A y.val; let Z := test f A w.val
      (B x).val =
        fieldDerivative f A X (fieldDerivative f A Y Z) z -
        fieldDerivative f A Y (fieldDerivative f A X Z) z -
        induced f A (fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)) Z z) ∧
    LinearMap.trace ℝ (tangent f z) B = 4 * normalizedMetric f z y.val w.val

omit hf hp he hr hz in
theorem induced_zero (f : W → ℝ) (A : W →L[ℂ] W) (V : W → W) (z : W) :
    induced f A 0 V z = 0 := by
  have h : gamma (0:W) (matrix f) z = 0 := by ext i j; rw [gamma_expand]; simp
  simp [induced,along,Christoffel,h,proj,rat]

theorem tangent_ricci (ric : ∀ u w, ricci f z u w = 0) : TangentEinstein f A z := by
  intro y w
  obtain ⟨B,hB,htr⟩ := level_ricci A hf hp he hr hz ric y w
  refine ⟨B,?_,htr⟩
  intro x
  dsimp only
  rw [test_bracket A hf.self_of_nhds hz x.property y.property,induced_zero,sub_zero,
    test_commutator A hf hp he hr hz x.property y.property]
  exact hB x

#print axioms tangent_ricci
end PolarVolumes.Analytic.Levi.Kaehler
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

open Levi.Kaehler

theorem tangent_chart {t : W} (ht : t ∈ cylinder) (hu : 2 * c.choose (P.write t) = 1) :
    TangentEinstein (c.choose ∘ P.write) (eulerMap (P.velocities z)) t := by
  have hs (x : W) (hx : x ∈ cylinder) : ContDiffAt ℝ ∞ (c.choose ∘ P.write) x :=
    (c.choose_spec.2.2.2.2.2 P x hx).1
  have h := open_cylinder.eventually_mem ht
  exact tangent_ricci _ (h.mono (fun x hx => (hs x hx).of_le (by simp)))
    (h.mono (fun x hx => (c.choose_spec.2.2.2.2.2 P x hx).2.2.2.2.2.1))
    (h.mono (fun x hx => (P.chart_radial_metric z c.choose hs c.choose_spec.2.2.1
      c.choose_spec.2.1 x hx).1))
    (h.mono (fun x hx => P.radial_df z c.choose hs c.choose_spec.2.2.1 x hx))
    hu (c.choose_spec.2.2.2.2.2 P t ht).2.2.2.2.2.2

variable (e : Coord ≃L[ℝ] Domain)

theorem tangent_lift (x : Domain) :
    TangentEinstein (c.choose ∘ P.write) (eulerMap (P.velocities z))
      (liftChart c cov hp P a e x) :=
  tangent_chart c P (lift_cyl c cov hp P a e x) (lift_unit c cov hp P a e x)

#print axioms tangent_lift
end PolarVolumes.Analytic.LinkIntegral
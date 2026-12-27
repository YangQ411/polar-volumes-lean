import Results.FieldGauss

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} {X Y Z : W → W}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → W} {b : E}

def TangentAlong (f : W → ℝ) (L : E → W) (b : E) (Z : W → W) : Prop :=
  ∀ᶠ t in 𝓝 b, fderiv ℝ f (L t) (Z (L t)) = 0

theorem along_annihilator (hL : DifferentiableAt ℝ L b)
    (hr : LinearMap.range (fderiv ℝ L b).toLinearMap = tangent f (L b))
    (hf : ContDiffAt ℝ 4 f (L b)) (hZ : DifferentiableAt ℝ Z (L b))
    (ht : TangentAlong f L b Z) (u : tangent f (L b)) :
    fderiv ℝ (annihilator f Z) (L b) u.val = 0 := by
  have ha : DifferentiableAt ℝ (annihilator f Z) (L b) :=
    ((hf.fderiv_right (m:=3) (by norm_num)).differentiableAt (by simp)).clm_apply hZ
  have e : (annihilator f Z ∘ L) =ᶠ[𝓝 b] fun _ => 0 := ht
  have h := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp b ha hL,fderiv_fun_const] at h
  obtain ⟨v,hv⟩ := (le_of_eq hr.symm) u.property
  rw [← hv]
  exact DFunLike.congr_fun h v

def EinsteinAlong (f : W → ℝ) (A : W →L[ℂ] W) (L : E → W) (b : E) : Prop :=
  let z := L b
  (∀ x : tangent f z, ∃ X : W → W, X z = x.val ∧ ContDiffAt ℝ 2 X z ∧ TangentAlong f L b X) ∧
  ∀ y w : tangent f z, ∃ B : tangent f z →ₗ[ℝ] tangent f z,
    (∀ (x : tangent f z) (X Y Z : W → W),
      X z = x.val → Y z = y.val → Z z = w.val →
      DifferentiableAt ℝ X z → DifferentiableAt ℝ Y z → ContDiffAt ℝ 2 Z z →
      TangentAlong f L b Z → (B x).val = fieldCurve f A X Y Z z) ∧
    LinearMap.trace ℝ (tangent f z) B = 4 * normalizedMetric f z y.val w.val

theorem along_ricci (A : W →L[ℂ] W)
    (hL : DifferentiableAt ℝ L b)
    (hT : LinearMap.range (fderiv ℝ L b).toLinearMap = tangent f (L b))
    (hf : ∀ᶠ t in 𝓝 (L b), ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 (L b), (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 (L b), ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : ∀ᶠ t in 𝓝 (L b), fderiv ℝ f t (A t) = 2 * f t) (hz : 2 * f (L b) = 1)
    (ric : ∀ u w, ricci f (L b) u w = 0) : EinsteinAlong f A L b := by
  constructor
  · intro x
    have hn := hz.trans_ne one_ne_zero
    have ht := hf.self_of_nhds
    refine ⟨test f A x.val,test_at A x.property,?_,?_⟩
    · have hd : ContDiffAt ℝ 2 (fderiv ℝ f) (L b) := ht.fderiv_right (by norm_num)
      have hd' : ContDiffAt ℝ 2 f (L b) := ht.of_le (by norm_num)
      have hA : ContDiffAt ℝ 2 (fun t => A t) (L b) := (A.restrictScalars ℝ).contDiff.contDiffAt
      exact contDiffAt_const.sub (((hd.clm_apply contDiffAt_const).div
        (contDiffAt_const.mul hd') hn).smul hA)
    have hn' : ∀ᶠ t in 𝓝 (L b), 2 * f t ≠ 0 :=
      (continuousAt_const.mul ht.continuousAt).eventually_ne hn
    exact hL.continuousAt.eventually ((hr.and hn').mono (fun t h =>
      test_tangent A h.1 h.2 x.val))
  intro y w
  obtain ⟨B,hB,htr⟩ := variable_ricci A hf hp he hr hz ric y w
  refine ⟨B,?_,htr⟩
  intro x X Y Z e₁ e₂ e₃ hX hY hZ ht
  exact hB x X Y Z e₁ e₂ e₃ hX hY hZ
    (along_annihilator hL hT hf.self_of_nhds (hZ.differentiableAt (by simp)) ht)

#print axioms along_ricci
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

variable (e : Coord ≃L[ℝ] Domain)

theorem level_einstein (x : Domain) :
    EinsteinAlong (c.choose ∘ P.write) (eulerMap (P.velocities z))
      (liftChart c cov hp P a e) x := by
  let t := liftChart c cov hp P a e x
  have ht : t ∈ cylinder := lift_cyl c cov hp P a e x
  have hu := lift_unit c cov hp P a e x
  have hs (x : W) (hx : x ∈ cylinder) : ContDiffAt ℝ ∞ (c.choose ∘ P.write) x :=
    (c.choose_spec.2.2.2.2.2 P x hx).1
  have h := open_cylinder.eventually_mem ht
  exact along_ricci _ (lift_diff c cov hp P a e x) (lift_tangent c cov hp P a e x)
    (h.mono (fun x hx => (hs x hx).of_le (by simp)))
    (h.mono (fun x hx => (c.choose_spec.2.2.2.2.2 P x hx).2.2.2.2.2.1))
    (h.mono (fun x hx => (P.chart_radial_metric z c.choose hs c.choose_spec.2.2.1
      c.choose_spec.2.1 x hx).1))
    (h.mono (fun x hx => P.radial_df z c.choose hs c.choose_spec.2.2.1 x hx))
    hu (c.choose_spec.2.2.2.2.2 P t ht).2.2.2.2.2.2

#print axioms level_einstein
end PolarVolumes.Analytic.LinkIntegral
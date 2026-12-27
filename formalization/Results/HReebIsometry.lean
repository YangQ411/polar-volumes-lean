import Results.HReebSmooth
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory Dynamics
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 440000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



variable (b : U) (g : Coord ≃L[ℝ] Domain)

theorem unit_over (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) :
    P.diagonal (compact t) (liftChart c cov hp P a e x) ∈ P.overlap Q := by
  refine ⟨P.diagonal_cylinder (compact_torus t) (lift_cyl c cov hp P a e x),?_⟩
  change P.write (P.diagonal (compact t) _) ∈ Q.source
  rw [write_action]
  exact h.1

theorem unit_transition (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) :
    liftChart c cov hp Q b g (chartAction c cov hp P Q a e b g t x) =
      P.transition Q (P.diagonal (compact t) (liftChart c cov hp P a e x)) := by
  rw [Patch.transition,write_action]
  unfold liftChart chartAction
  rw [g.symm_apply_apply,(chart c cov hp Q b).left_inv h]

theorem unit_transition_diff (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) (u : Domain) :
    let A := chartAction c cov hp P Q a e b g t
    let L := liftChart c cov hp P a e
    let R := liftChart c cov hp Q b g
    let D := P.linearAction (compact t)
    fderiv ℝ R (A x) (fderiv ℝ A x u) =
      fderiv ℂ (P.transition Q) (D (L x)) (D (fderiv ℝ L x u)) := by
  intro A L R D
  let T := D.restrictScalars ℝ
  have hw : R ∘ A =ᶠ[𝓝 x] P.transition Q ∘ (T ∘ L) := by
    have hopen := (chart c cov hp Q b).open_source.preimage (unitAction_cont c cov hp P a e t)
    filter_upwards [hopen.eventually_mem (show x ∈ _ from h)] with y hy
    exact unit_transition c cov hp P Q a e b g t y hy
  have hA : DifferentiableAt ℝ A x := (fixed_action_smooth c cov hp P Q a e b g t x h).differentiableAt (by simp)
  have hL : DifferentiableAt ℝ L x := lift_diff c cov hp P a e _
  have hR : DifferentiableAt ℝ R (A x) := lift_diff c cov hp Q b g _
  have ht : DifferentiableAt ℂ (P.transition Q) ((T ∘ L) x) :=
    (P.analytic_transition Q _ (unit_over c cov hp P Q a e b t x h)).differentiableAt
  have hh := hw.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x hR hA,fderiv_comp x (ht.restrictScalars ℝ) (T.differentiableAt.comp x hL),
    fderiv_comp x T.differentiableAt hL,T.hasFDerivAt.fderiv,
    ht.fderiv_restrictScalars ℝ] at hh
  exact DFunLike.congr_fun hh u

theorem unit_isometry (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) (u w : Domain) :
    let A := chartAction c cov hp P Q a e b g t
    levelMetric c cov hp P a e x u w =
      levelMetric c cov hp Q b g (A x) (fderiv ℝ A x u) (fderiv ℝ A x w) := by
  have hs (p : W) (h' : p ∈ cylinder) := (c.choose_spec.2.2.2.2.2 P p h').1
  have hx := unit_over c cov hp P Q a e b t x h
  have h₁ := (hs _ hx.1).of_le (m:=2) (by simp)
  have h₂ := (c.choose_spec.2.2.2.2.2 Q _ (P.in_target Q hx)).1.of_le (m:=2) (by simp)
  have hd := fun u => unit_transition_diff c cov hp P Q a e b g t x h u
  dsimp only [levelMetric]
  rw [hd u,hd w,unit_transition c cov hp P Q a e b g t x h]
  exact (Patch.torus_isometry c.choose P t hs c.choose_spec.2.1 _
    (lift_cyl c cov hp P a e x) _ _).symm.trans
    (P.normalized_overlap Q c.choose hx h₂ h₁ _ _).2

#print axioms unit_isometry
end PolarVolumes.Analytic.LinkIntegral

import Results.HReebAction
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

def unitAction (t : Reduction.T) (x : Domain) : level (Section.potential c) :=
  action c.choose c.choose_spec.2.1 t ((chart c cov hp P a).symm (e.symm x))

def chartAction (t : Reduction.T) (x : Domain) : Domain :=
  g (chart c cov hp Q b (unitAction c cov hp P a e t x))

theorem write_action (t : Reduction.T) (x : Domain) :
    P.write (P.diagonal (compact t) (liftChart c cov hp P a e x)) =
      (unitAction c cov hp P a e t x).val := by
  rw [P.write_diagonal (compact_torus t) (lift_cyl c cov hp P a e x),
    lift_write,compact_act]
  rfl

theorem chartAction_eq (t : Reduction.T) (x : Domain) :
    chartAction c cov hp P Q a e b g t x =
      g (chart c cov hp Q b (project (Section.potential_data cov c)
        (P.write (P.diagonal (compact t) (liftChart c cov hp P a e x))))) := by
  rw [write_action,Section.project_level]
  rfl

theorem action_smooth_at (s : Space) (x : Domain)
    (h : unitAction c cov hp P a e (radians s) x ∈ (chart c cov hp Q b).source) :
    ContDiffAt ℝ ∞ (fun p : Space × Domain =>
      chartAction c cov hp P Q a e b g (radians p.1) p.2) (s,x) := by
  let L := liftChart c cov hp P a e
  let d := Section.potential_data cov c
  have hs (R : Patch v) (y : W) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (Section.potential c ∘ R.write) y :=
    (c.choose_spec.2.2.2.2.2 R y hy).1
  have h₁ := P.diagonal_cylinder (compact_torus (radians s)) (lift_cyl c cov hp P a e x)
  have h₂ : project d (P.write (P.diagonal (compact (radians s)) (L x))) ∈
      (chart c cov hp Q b).source := by
    unfold L
    rw [write_action,Section.project_level]
    exact h
  have h₃ := Section.smooth_in d hp hs P Q b _ h₁ h₂
  have hl : ContDiff ℝ ∞ (fun p : Space × Domain => (p.1,L p.2)) :=
    contDiff_fst.prodMk ((lift_smooth c cov hp P a e).comp contDiff_snd)
  have hd := (angle_diagonal_smooth P).comp hl
  simp only [chartAction_eq]
  have h₄ := h₃.snd.comp (s,x) (hd.contDiffAt (x:=(s,x)))
  exact (g.contDiff.contDiffAt.comp (s,x) h₄ : ContDiffAt ℝ ∞ (g ∘ _) _)

theorem fixed_action_smooth (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) :
    ContDiffAt ℝ ∞ (chartAction c cov hp P Q a e b g t) x := by
  obtain ⟨s,rfl⟩ := radians_surjective t
  exact (action_smooth_at c cov hp P Q a e b g s x h).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem unitAction_cont (t : Reduction.T) : Continuous (unitAction c cov hp P a e t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (action c.choose c.choose_spec.2.1 t).continuous.continuousAt.comp
    (((chart c cov hp P a).symm.continuousAt (chart_full c cov hp P a _)).comp
      e.symm.continuous.continuousAt)

#print axioms action_smooth_at
end PolarVolumes.Analytic.LinkIntegral

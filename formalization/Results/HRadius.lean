import Results.EinsteinSection
import Results.IntrinsicCone
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 55000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)


def logParameter : Ioi (0:ℝ) ≃ₜ ℝ where
  toFun r := Real.log r.val
  invFun t := ⟨Real.exp t, Real.exp_pos t⟩
  left_inv r := Subtype.ext (Real.exp_log r.property)
  right_inv := Real.log_exp
  continuous_toFun := continuous_subtype_val.log (fun p => ne_of_gt p.property)
  continuous_invFun := Real.continuous_exp.subtype_mk _

def positiveProduct {Φ : target v → ℝ} (d : Data z Φ) :
    (Ioi (0:ℝ) × level Φ) ≃ₜ target v :=
  (logParameter.prodCongr (Homeomorph.refl _)).trans (Section.product d)

theorem positive_radius {Φ : target v → ℝ} (d : Data z Φ) (x : target v) :
    ((positiveProduct d).symm x).1.val ^ 2 = 2 * Φ x := by
  change Real.exp (Real.log (2 * Φ x) / 2) ^ 2 = 2 * Φ x
  rw [pow_two,← Real.exp_add,add_halves,Real.exp_log (mul_pos (by norm_num) (d.pos x))]

def radiusLift (t : ℝ × Domain) :=
  coneAction (P.velocities z) (t.1,liftChart c cov hp P a e t.2)

theorem radius_identity (r : Ioi (0:ℝ)) (x : Domain) :
    P.write (radiusLift c cov hp P a e (r.val,x)) =
      positiveProduct (Section.potential_data cov c)
        (r,(chart c cov hp P a).symm (e.symm x)) := by
  unfold radiusLift
  rw [P.write_coneAction _ _ (lift_cyl c cov hp P a e x),lift_write]
  rfl

theorem radius_splitting (r : ℝ) (hr : 0 < r) (x u w : Domain) (s t : ℝ) :
    let L := radiusLift c cov hp P a e
    normalizedMetric (c.choose ∘ P.write) (L (r,x))
      (fderiv ℝ L (r,x) (s,u)) (fderiv ℝ L (r,x) (t,w)) =
      s*t + r^2 * levelMetric c cov hp P a e x u w := by
  let l := liftChart c cov hp P a e
  let C := coneAction (P.velocities z)
  let g := fun p : ℝ × Domain => (p.1,l p.2)
  have hd := (hasFDerivAt_fst (𝕜:=ℝ) (p:=(r,x))).prodMk
    (((lift_smooth c cov hp P a e).differentiable (by simp) x).hasFDerivAt.comp
      (r,x) (hasFDerivAt_snd (𝕜:=ℝ) (p:=(r,x))))
  have hd' := ((smooth_action (P.velocities z) hr (l x)).differentiableAt
    (by simp)).hasFDerivAt.comp (r,x) hd
  intro L
  change normalizedMetric (c.choose ∘ P.write) (L (r,x)) (fderiv ℝ (C ∘ g) (r,x) _) (fderiv ℝ (C ∘ g) (r,x) _) = _
  have hx : HasFDerivAt (C ∘ g) _ (r,x) := hd'
  rw [hx.fderiv]
  exact P.chart_cone_splitting z c.choose (fun y hy => (c.choose_spec.2.2.2.2.2 P y hy).1)
    c.choose_spec.2.2.1 c.choose_spec.2.1 (lift_cyl c cov hp P a e x)
    (lift_unit c cov hp P a e x) hr (realization c cov hp P a e x u).property (realization c cov hp P a e x w).property s t

#print axioms radius_splitting
end PolarVolumes.Analytic.LinkIntegral

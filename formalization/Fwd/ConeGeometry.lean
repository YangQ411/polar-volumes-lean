import Fwd.Chart
noncomputable section
namespace Fwd.Realization
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Levi Levi.Kaehler Area Transverse
open ConeHessian Dynamics Moment Comparison Patch
open PolarVolumes.Reduction.Patch (Coord U)
open scoped ENNReal ContDiff Manifold Real Topology Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 48000
set_option synthInstance.maxHeartbeats 900000
variable {ι : Type} [Fintype ι] {v : ι → PentagonToric.Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S) (cov : Covering v)
    (hp : ReebSlice.positive v (direction z))


theorem cone :
    ConeCharts (dd c cov hp) (gg c cov hp) (xx c cov hp) (aa c)
      (positiveProduct (Section.potential_data cov c))
      (fun i => i.1.chart) (fun i => c.choose ∘ i.1.write)
      (fun i => eulerMap (i.1.velocities z))
      (fun i => radiusLift c cov hp i.1 i.2 modelEquiv)
      (fun i => liftChart c cov hp i.1 i.2 modelEquiv) := by
  refine ⟨fun q => ⟨((cov q).choose,0),(cov q).choose_spec⟩,?_,?_,?_,?_,?_⟩
  · intro i j t ht
    exact ⟨i.1.analytic_transition j.1 t ht,
      Intrinsic.transition_metric c i.1 j.1 ht,
      (Intrinsic.connection_geometry c).2.1 i.1 j.1 t ht⟩
  · intro i t ht
    have h := (Intrinsic.globalGeometry c cov hp).2.2.2 i.1 t ht
    have hs := (c.choose_spec.2.2.2.2.2 i.1 t ht).1
    have h₂ := hs.of_le (m:=2) (by simp)
    refine ⟨hs,positive_radius (Section.potential_data cov c) (i.1.write t),
      fun u hu => (normalized_positive h₂ (c.choose_spec.2.2.2.2.2 i.1 t ht).2.2.2.2.2.1 u hu).1,
      Intrinsic.radial_pair c i.1 ht,⟨metric_J h₂,h.2,?_⟩,h.1⟩
    intro u V hV
    rw [fderiv_const_smul hV,smul_add]
    simp only [Christoffel, Matrix.mulVec_smul, smul_apply]
  · intro i r hr x
    let l := liftChart c cov hp i.1 i.2 modelEquiv
    have hl : ContDiffAt ℝ ∞ l x := (lift_smooth c cov hp i.1 i.2 modelEquiv).contDiffAt
    refine ⟨?_,preserves_cylinder _ r (lift_cyl c cov hp i.1 i.2 modelEquiv x),
      fun hr => radius_identity c cov hp i.1 i.2 modelEquiv ⟨r,hr⟩ x,
      fun u w s t => radius_splitting c cov hp i.1 i.2 modelEquiv r hr x u w s t⟩
    have hh : ContDiffAt ℝ ∞ (fun y : ℝ × Domain => (y.1,l y.2)) (r,x) :=
      contDiffAt_fst.prodMk (hl.comp (r,x) (f:=Prod.snd) contDiffAt_snd)
    exact (smooth_action (i.1.velocities z) hr (l x)).comp (r,x) hh
  · intro i x
    refine ⟨?_,lift_smooth c cov hp i.1 i.2 modelEquiv,
      levelXi_lift c cov hp i.1 i.2 modelEquiv x,?_⟩
    · funext k
      simp [radiusLift,coneAction]
    · exact coordinate_einstein c cov hp i.1 i.2 modelEquiv x
  · intro t i x hx
    refine ⟨i,i.1.diagonal (compact t),(i.1.linearAction (compact t)).analyticAt _,
      i.1.diagonal_cylinder (compact_torus t) hx,?_⟩
    filter_upwards [open_cylinder.eventually_mem hx] with u hu
    let E := positiveProduct (Section.potential_data cov c)
    have e : i.1.write (i.1.diagonal (compact t) u) = twist t (i.1.write u) :=
      (i.1.write_diagonal (compact_torus t) hu).trans (compact_act t _)
    refine e.trans ?_
    have hcomm (y : target v) : twist t y = E ((E.symm y).1, aa c t (E.symm y).2) := by
      obtain ⟨⟨r,p⟩,rfl⟩ := E.surjective y
      rw [E.symm_apply_apply]
      exact Dynamics.commute z t (Real.log r.val) p.val
    exact hcomm (i.1.write u)

#check cone
#print axioms cone
end Fwd.Realization

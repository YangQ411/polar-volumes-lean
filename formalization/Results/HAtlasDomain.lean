import Results.HAtlasManifold
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral.Intrinsic
open Area Transverse Set Filter Patch Levi Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
open Levi.Kaehler

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q R : Patch v)


open scoped Manifold

theorem level_coverage (x : Section.level c.choose) :
    ∃ (P : Patch v) (a : U) (t : Domain), x ∈ (LinkIntegral.chart c cov hp P a).source ∧
      point c cov hp P a modelEquiv t = x.val := by
  obtain ⟨P,p⟩ := cov x.val
  let a := (Section.readLevel P z x).2.2
  let C := LinkIntegral.chart c cov hp P a
  have hx : x ∈ C.source := ⟨p,mem_univ _,mem_univ _,Stereo.centered _⟩
  refine ⟨P,a,modelEquiv (C x),hx,?_⟩
  rw [point,modelEquiv.symm_apply_apply]
  exact congrArg Subtype.val (C.left_inv hx)

def plotDerivative (F : Domain → target v) (x u : Domain) : W :=
  letI := Patch.analyticSpace cov
  tangentSpaceCastModel 𝓘(ℝ,W) (F x)
    (mfderiv 𝓘(ℝ,Domain) 𝓘(ℝ,W) F x ((tangentSpaceCastModel 𝓘(ℝ,Domain) x).symm u))

variable (a : U) (e : Coord ≃L[ℝ] Domain)

theorem level_derivative (t u : Domain) :
    plotDerivative cov (point c cov hp P a e) t u = levelLift c cov hp P a e t u := by
  let L := liftChart c cov hp P a e
  have he (s : Domain) : P.write (L s) = point c cov hp P a e s := lift_write c cov hp P a e s
  have ha : P.write ∘ L = point c cov hp P a e := funext he
  have hd : plotDerivative cov (P.write ∘ L) t u =
      frame cov P (P.write (L t)) (P.chart.map_target (lift_cyl c cov hp P a e t))
        (fderiv ℝ L t u) :=
    plot_mfderiv cov P L t (lift_diff c cov hp P a e t) (lift_cyl c cov hp P a e t) u
  rw [ha] at hd
  exact hd.trans (congrArg (fun w => between P (chosen cov w) w (fderiv ℝ L t u)) (he t))

theorem level_frame_change (b : U) (g : Coord ≃L[ℝ] Domain) {x : Domain}
    (h : x ∈ valid c cov hp P Q a e b) (u : Domain) :
    let A := switch c cov hp P Q a e b g
    point c cov hp Q b g (A x) = point c cov hp P a e x ∧
      levelLift c cov hp Q b g (A x) (fderiv ℝ A x u) = levelLift c cov hp P a e x u := by
  intro A
  have hp' := point_source c cov hp P a e x
  have hq' := point_source c cov hp Q b g (A x)
  have hA : point c cov hp Q b g (A x) = point c cov hp P a e x := by
    unfold point A switch
    rw [g.symm_apply_apply]
    exact congrArg Subtype.val ((LinkIntegral.chart c cov hp Q b).left_inv h.2)
  refine ⟨hA,?_⟩
  change frame cov Q _ hq' (fderiv ℝ (liftChart c cov hp Q b g) (A x) (fderiv ℝ A x u)) = _
  have hd := switch_deriv c cov hp P Q a e b g h u
  change fderiv ℝ _ (A x) (fderiv ℝ A x u) = _ at hd
  rw [hd]
  have hq : point c cov hp P a e x ∈ Q.source := hA ▸ hq'
  have eq : frame cov Q _ hq' = frame cov Q _ hq := by
    exact LinearEquiv.ext fun w => congrArg (fun t => between Q (chosen cov t) t w) hA
  rw [eq]
  exact frame_change cov P Q hp' hq _

#print axioms level_derivative
#print axioms level_frame_change

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

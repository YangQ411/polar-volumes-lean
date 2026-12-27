import Results.HAtlasInduced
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


variable (a : U) (e : Coord ≃L[ℝ] Domain)

def basisField (v : Domain) (t : W) : W :=
  fderiv ℝ (liftChart c cov hp P a e) (readBack c cov hp P a e t) v

theorem basis_eq (x v : Domain) :
    basisField c cov hp P a e v (liftChart c cov hp P a e x) =
      fderiv ℝ (liftChart c cov hp P a e) x v := by
  rw [basisField,show readBack c cov hp P a e (liftChart c cov hp P a e x) = x from
    congrFun (readBack_lift c cov hp P a e) x]

theorem basis_smooth (x v : Domain) : ContDiffAt ℝ ∞ (basisField c cov hp P a e v)
    (liftChart c cov hp P a e x) := by
  let L := liftChart c cov hp P a e
  let C := LinkIntegral.chart c cov hp P a
  let d := Section.potential_data cov c
  have hx : Section.project d (P.write (L x)) ∈ C.source := by
    unfold L
    rw [lift_write,Section.project_level]
    exact C.map_target (chart_full c cov hp P a _)
  have ht := Section.smooth_in d hp (fun Q _ h => smooth_potential c Q h) P P a _
    (lift_cyl c cov hp P a e x) hx
  have hb : ContDiffAt ℝ ∞ (readBack c cov hp P a e) (L x) :=
    e.contDiff.contDiffAt.comp _ ht.snd
  have hd : ContDiff ℝ ∞ (fderiv ℝ L) := (lift_smooth c cov hp P a e).fderiv_right (by simp)
  exact (hd.contDiffAt.comp _ hb).clm_apply contDiffAt_const

theorem induced_coefficient (x u v b : Domain) :
    let L := liftChart c cov hp P a e
    let D := fderiv ℝ L x
    IsCoefficient c cov hp P a e x u v b ↔ D b =
      induced (c.choose ∘ P.write) (eulerMap (P.velocities z)) (D u)
        (basisField c cov hp P a e v) (L x) := by
  intro L D
  let B := basisField c cov hp P a e v
  have h : B ∘ L = fun t => fderiv ℝ L t v := funext (fun t => basis_eq c cov hp P a e t v)
  have hL : DifferentiableAt ℝ L x := lift_diff c cov hp P a e x
  have hB : DifferentiableAt ℝ B (L x) := (basis_smooth c cov hp P a e x v).differentiableAt (by simp)
  have hL' : DifferentiableAt ℝ (fderiv ℝ L) x :=
    ((lift_smooth c cov hp P a e).fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have dh := fderiv_comp x hB hL
  rw [h,(hL'.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv] at dh
  have hv : fderiv ℝ B (L x) (D u) = fderiv ℝ (fderiv ℝ L) x u v := by
    have h' := DFunLike.congr_fun dh.symm u
    simpa [D] using h'
  rw [coefficient_iff,induced,along]
  rw [show fderiv ℝ (basisField c cov hp P a e v) (L x) (D u) = _ from hv]
  rw [show basisField c cov hp P a e v (L x) = _ from basis_eq c cov hp P a e x v]
  rfl

#print axioms induced_coefficient

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

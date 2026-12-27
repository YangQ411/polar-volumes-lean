import Results.EinsteinSection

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


variable {x : target v}

theorem cross_mem (p : x ∈ P.source) (q : x ∈ Q.source) :
    P.read x ∈ P.overlap Q := by
  refine ⟨P.chart.map_source p,?_⟩
  change P.write (P.read x) ∈ Q.source
  rwa [P.write_read _ p]

theorem trans_read (p : x ∈ P.source) : P.transition Q (P.read x) = Q.read x := by
  rw [transition,P.write_read _ p]

def between (x : target v) := fderiv ℂ (P.transition Q) (P.read x)

theorem self_basis (p : x ∈ P.source) (u : W) : between P P x u = u := by
  have h : P.transition P =ᶠ[𝓝 (P.read x)] id := by
    filter_upwards [open_cylinder.eventually_mem (show P.read x ∈ cylinder from P.chart.map_source p)]
      with w hw
    exact P.read_write w hw
  rw [between,h.fderiv_eq,fderiv_id]
  rfl

theorem cocycle (p : x ∈ P.source) (q : x ∈ Q.source) (r : x ∈ R.source) (u : W) :
    between Q R x (between P Q x u) = between P R x u := by
  have h : P.transition R =ᶠ[𝓝 (P.read x)] Q.transition R ∘ P.transition Q := by
    have ho : IsOpen (P.overlap Q) := (P.chart.symm.trans Q.chart).open_source
    filter_upwards [ho.eventually_mem (cross_mem P Q p q)] with y hy
    exact congrArg R.read (Q.write_read _ hy.2).symm
  have hQ := (P.analytic_transition Q _ (cross_mem P Q p q)).differentiableAt
  have hR := (Q.analytic_transition R _ (cross_mem Q R q r)).differentiableAt
  have hR' : DifferentiableAt ℂ (Q.transition R) (P.transition Q (P.read x)) := by
    rwa [trans_read P Q p]
  unfold between
  rw [h.fderiv_eq,fderiv_comp _ hR' hQ,trans_read P Q p]
  rfl

def chosen (x : target v) : Patch v := (cov x).choose

theorem chosen_mem (x : target v) : x ∈ (chosen cov x).source := (cov x).choose_spec

/-- A vector at x is represented in one covering patch. frame converts components
from any other admissible patch. The cocycle makes this model independent of the cover choice. -/
def frame (x : target v) (p : x ∈ P.source) : W ≃ₗ[ℂ] W where
  toFun := between P (chosen cov x) x
  invFun := between (chosen cov x) P x
  left_inv u := (cocycle P _ P p (chosen_mem cov x) p u).trans (self_basis P p u)
  right_inv u := (cocycle _ P _ (chosen_mem cov x) p (chosen_mem cov x) u).trans
    (self_basis _ (chosen_mem cov x) u)
  map_add' := map_add _
  map_smul' := map_smul _

theorem frame_change (p : x ∈ P.source) (q : x ∈ Q.source) (u : W) :
    frame cov Q x q (between P Q x u) = frame cov P x p u :=
  cocycle P Q _ p q (chosen_mem cov x) u

#print axioms frame_change

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

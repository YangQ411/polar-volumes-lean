import Results.HAtlasFrame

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


def coneMetric (x : target v) : W →L[ℝ] W →L[ℝ] ℝ :=
  normalizedMetric (c.choose ∘ (chosen cov x).write) ((chosen cov x).read x)

def coneOmega (x : target v) : W [⋀^Fin 2]→L[ℝ] ℝ :=
  normalizedOmega (c.choose ∘ (chosen cov x).write) ((chosen cov x).read x)

def coneDf (x : target v) : W →L[ℝ] ℝ :=
  fderiv ℝ (c.choose ∘ (chosen cov x).write) ((chosen cov x).read x)

theorem smooth_potential {y : W} (h : y ∈ cylinder) :
    ContDiffAt ℝ ∞ (c.choose ∘ P.write) y := (c.choose_spec.2.2.2.2.2 P y h).1

theorem matrix_pos {y : W} (h : y ∈ cylinder) :
    (matrix (c.choose ∘ P.write) y).PosDef :=
  (c.choose_spec.2.2.2.2.2 P y h).2.2.2.2.2.1

theorem cross_df {y : W} (h : y ∈ P.overlap Q) (u : W) :
    fderiv ℝ (c.choose ∘ Q.write) (P.transition Q y) (fderiv ℂ (P.transition Q) y u) =
      fderiv ℝ (c.choose ∘ P.write) y u := by
  have hQ := (smooth_potential c Q (P.in_target Q h)).differentiableAt (by simp)
  have ht := (P.analytic_transition Q y h).differentiableAt
  rw [(P.potential_transfer Q c.choose h).fderiv_eq,fderiv_comp y hQ (ht.restrictScalars ℝ),
    ht.fderiv_restrictScalars ℝ]
  rfl

theorem metric_pull {x : target v} (p : x ∈ P.source) (u w : W) :
    coneMetric c cov x (frame cov P x p u) (frame cov P x p w) =
      normalizedMetric (c.choose ∘ P.write) (P.read x) u w ∧
    coneOmega c cov x ![frame cov P x p u,frame cov P x p w] =
      normalizedOmega (c.choose ∘ P.write) (P.read x) ![u,w] ∧
    coneDf c cov x (frame cov P x p u) = fderiv ℝ (c.choose ∘ P.write) (P.read x) u := by
  let Q := chosen cov x
  have h := cross_mem P Q p (chosen_mem cov x)
  have hP := smooth_potential c P h.1
  have hQ := smooth_potential c Q (P.in_target Q h)
  have hg := P.normalized_overlap Q c.choose h (hQ.of_le (by simp)) (hP.of_le (by simp)) u w
  have hd := cross_df c P Q h u
  rw [trans_read P Q p] at hg hd
  exact ⟨hg.2.symm,hg.1.symm,hd⟩

#print axioms metric_pull

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

import Results.HAtlasLevel
import Results.HAtlasChange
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
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem plot_mfderiv (L : E → W) (t : E) (hL : DifferentiableAt ℝ L t) (h : L t ∈ cylinder)
    (u : E) :
    letI := Patch.analyticSpace cov
    let y := P.write (L t)
    (tangentSpaceCastModel 𝓘(ℝ,W) y)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) (P.write ∘ L) t ((tangentSpaceCastModel 𝓘(ℝ,E) t).symm u)) =
      frame cov P y (P.chart.map_target h) (fderiv ℝ L t u) := by
  letI := Patch.analyticSpace cov
  let y := P.write (L t)
  let Q := chosen cov y
  let A := P.transition Q
  let D := (fderiv ℝ A (L t)).comp (fderiv ℝ L t)
  have hQ : L t ∈ P.overlap Q := ⟨h,chosen_mem cov y⟩
  have ha := (P.analytic_transition Q _ hQ).differentiableAt.restrictScalars ℝ
  let B := (tangentSpaceCastModel 𝓘(ℝ,W) y).symm.toContinuousLinearMap ∘L D ∘L
    (tangentSpaceCastModel 𝓘(ℝ,E) t).toContinuousLinearMap
  have hd : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,W) (P.write ∘ L) t B := by
    refine ⟨(P.write_cont.continuousAt (open_cylinder.mem_nhds h)).comp hL.continuousAt,?_⟩
    exact (ha.hasFDerivAt.comp t hL.hasFDerivAt).hasFDerivWithinAt
  rw [hd.mfderiv]
  change fderiv ℝ (P.transition Q) (L t) (fderiv ℝ L t u) =
    fderiv ℂ (P.transition Q) (P.read (P.write (L t))) (fderiv ℝ L t u)
  rw [real_transition P Q hQ,P.read_write _ h]
  rfl

#print axioms plot_mfderiv

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

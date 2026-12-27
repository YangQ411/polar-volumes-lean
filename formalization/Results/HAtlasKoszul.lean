import Results.HAtlasMetric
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : W → ℝ} {F : E → W} {t : E}

def pull (g : W → ℝ) (F : E → W) (t u v : E) : ℝ :=
  normalizedMetric g (F t) (fderiv ℝ F t u) (fderiv ℝ F t v)

def accelerate (g : W → ℝ) (F : E → W) (t u v : E) : W :=
  fderiv ℝ (fderiv ℝ F) t u v +
    Christoffel (matrix g) (F t) (fderiv ℝ F t u) (fderiv ℝ F t v)

theorem metric_rule (hF : ContDiffAt ℝ 2 F t) (hg : ContDiffAt ℝ 4 g (F t))
    (hpos : (matrix g (F t)).PosDef) (u v w : E) :
    fderiv ℝ (fun s => pull g F s v w) t u =
      normalizedMetric g (F t) (accelerate g F t u v) (fderiv ℝ F t w) +
      normalizedMetric g (F t) (fderiv ℝ F t v) (accelerate g F t u w) := by
  let D := fderiv ℝ F t
  have d := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have d' := ((hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have dg := (real_pair_diff hg).hasFDerivAt
  have h := real_compatible hg hpos (D u) (D v) (D w)
  rw [((dg.clm_apply (hasFDerivAt_const (D v) (F t))).clm_apply
    (hasFDerivAt_const (D w) (F t))).fderiv] at h
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add] at h
  have m := ((dg.comp t d).clm_apply (d'.clm_apply (hasFDerivAt_const v t))).clm_apply
    (d'.clm_apply (hasFDerivAt_const w t))
  unfold pull accelerate
  erw [m.fderiv]
  unfold D at h
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add,map_add,h,Function.comp_apply]
  ring

theorem pull_koszul (hF : ContDiffAt ℝ 2 F t) (hg : ContDiffAt ℝ 4 g (F t))
    (hpos : (matrix g (F t)).PosDef) (u v w : E) :
    2 * normalizedMetric g (F t) (accelerate g F t u v) (fderiv ℝ F t w) =
      fderiv ℝ (fun s => pull g F s v w) t u +
      fderiv ℝ (fun s => pull g F s u w) t v -
      fderiv ℝ (fun s => pull g F s u v) t w := by
  have hs (a b : E) : accelerate g F t a b = accelerate g F t b a := by
    rw [accelerate,accelerate,(hF.isSymmSndFDerivAt (by simp)).eq a b,
      real_torsion_free (hg.of_le (by norm_num))]
  rw [metric_rule hF hg hpos,metric_rule hF hg hpos,metric_rule hF hg hpos,
    hs v u,hs w u,hs w v,metric_symm (hg.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4))
      (accelerate g F t u w) (fderiv ℝ F t v)]
  ring

#print axioms pull_koszul

end PolarVolumes.Analytic.LinkIntegral.Intrinsic

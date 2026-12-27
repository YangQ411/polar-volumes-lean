import Fwd.Volume

noncomputable section
namespace Fwd
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Area Transverse
open ConeHessian Dynamics Moment Comparison Analytic.Patch
open Sharp RoundTwo.Gen Realization
open scoped ENNReal ContDiff Manifold Real Topology Classical IntermediateField
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 65000
set_option synthInstance.maxHeartbeats 900000

variable {m : ℕ} {s : Param m ℤ} {z : Plane}
    {S : Solution (interior (body (ray s) z))}
    (hs : Strict (Sharp.point s))
    (c : ChartConclusion (ray s) z S) (hp : ReebSlice.positive (ray s) (direction z))

theorem degree (hw : Sharp.Witness (m+3) (hull (Sharp.point s)) z)
    (ν : Measure (Section.level c.choose)) (hg : RiemannianMeasure c (covered hs) hp ν) :
    ℚ⟮(ν univ).toReal / π^3⟯ = ℚ⟮RoundTwo.Minimum.area (hull (Sharp.point s)) z⟯ ∧
    IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
    Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*m^2+m+1 := by
  have scalar : (ν univ).toReal / π^3 =
      algebraMap ℚ ℝ (2/27) * RoundTwo.Minimum.area (hull (Sharp.point s)) z := by
    rw [Fwd.volume hs c hp hw ν hg]
    norm_num
    ring
  have H := RoundTwo.Transfer.rescale (RoundTwo.Minimum.area (hull (Sharp.point s)) z)
    (2/27) (by norm_num)
  rw [← scalar] at H
  exact ⟨H.1.symm,H.2.2.mp hw.2.2.2.1,H.2.1.symm.trans
    (hw.2.2.2.2.trans (by simp [RoundTwo.budget]))⟩

theorem degreeFormula (m : ℕ) :
    2*((m:ℤ)+3)^2 - 11*(m+3:ℤ) + 16 = 2*(m:ℤ)^2 + m + 1 := by ring

#check degree
#print axioms degree
#check degreeFormula
#print axioms degreeFormula
end Fwd

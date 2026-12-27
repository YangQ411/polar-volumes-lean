import Results.HReebIsometry
import Results.HReebOverlap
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

omit [Fintype ι] in
theorem linear_euler (z : Plane) (t : Reduction.T) (y : W) :
    P.linearAction (compact t) (P.eulerField z y) =
      P.eulerField z (P.diagonal (compact t) y) := by
  funext i
  simp only [linearAction_apply,Patch.diagonal,eulerField]
  ring

theorem unit_Xi (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) :
    let A := chartAction c cov hp P Q a e b g t
    fderiv ℝ A x (levelXi c cov hp P a e x) = levelXi c cov hp Q b g (A x) := by
  intro A
  apply lift_injective c cov hp Q b g (A x)
  have ht := unit_transition_diff c cov hp P Q a e b g t x h (levelXi c cov hp P a e x)
  have hl := levelXi_lift c cov hp P a e x
  have hr := levelXi_lift c cov hp Q b g (A x)
  dsimp only at ht hl hr
  rw [ht,hl,hr,map_smul,linear_euler,map_smul,linearAction_apply]
  rw [euler_overlap P Q (unit_over c cov hp P Q a e b t x h)]
  unfold A
  rw [unit_transition c cov hp P Q a e b g t x h]

theorem unit_eta (t : Reduction.T) (x : Domain)
    (h : unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source) (u : Domain) :
    let A := chartAction c cov hp P Q a e b g t
    levelEta c cov hp P a e x ![u] =
      levelEta c cov hp Q b g (A x) ![fderiv ℝ A x u] := by
  intro A
  rw [levelXi_dual,levelXi_dual]
  have hi := unit_isometry c cov hp P Q a e b g t x h (levelXi c cov hp P a e x) u
  have ht := unit_Xi c cov hp P Q a e b g t x h
  dsimp only at hi ht
  rw [ht] at hi
  exact hi

#print axioms unit_Xi
#print axioms unit_eta
end PolarVolumes.Analytic.LinkIntegral

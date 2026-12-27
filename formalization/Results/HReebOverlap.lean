import Results.HReebContact
import Results.HReebAction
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

theorem levelXi_overlap {x : Domain} (hx : x ∈ valid c cov hp P Q a e b) :
    let A := switch c cov hp P Q a e b g
    fderiv ℝ A x (levelXi c cov hp P a e x) = levelXi c cov hp Q b g (A x) := by
  intro A
  apply lift_injective c cov hp Q b g (A x)
  have h := switch_deriv c cov hp P Q a e b g hx (levelXi c cov hp P a e x)
  dsimp only at h
  rw [h]
  have hl := levelXi_lift c cov hp P a e x
  have hr := levelXi_lift c cov hp Q b g (A x)
  dsimp only at hl hr
  rw [hl,hr,map_smul,euler_overlap P Q (valid_over c cov hp P Q a e b hx)]
  unfold A
  rw [switch_eq c cov hp P Q a e b g hx]

theorem levelEta_overlap {x : Domain} (hx : x ∈ valid c cov hp P Q a e b) (u : Domain) :
    let A := switch c cov hp P Q a e b g
    levelEta c cov hp P a e x ![u] =
      levelEta c cov hp Q b g (A x) ![fderiv ℝ A x u] := by
  intro A
  rw [levelXi_dual,levelXi_dual]
  have h := metric_overlap c cov hp P Q a e b g hx (levelXi c cov hp P a e x) u
  have h' := levelXi_overlap c cov hp P Q a e b g hx
  dsimp only at h h'
  rw [h'] at h
  exact h

theorem levelEta_d_overlap {x : Domain} (hx : x ∈ valid c cov hp P Q a e b) (u w : Domain) :
    let A := switch c cov hp P Q a e b g
    extDeriv (levelEta c cov hp P a e) x ![u,w] =
      extDeriv (levelEta c cov hp Q b g) (A x) ![fderiv ℝ A x u,fderiv ℝ A x w] := by
  intro A
  have h := valid_over c cov hp P Q a e b hx
  have h₁ := (c.choose_spec.2.2.2.2.2 P _ h.1).1.of_le (m:=2) (by simp)
  have h₂ := (c.choose_spec.2.2.2.2.2 Q _ (P.in_target Q h)).1.of_le (m:=2) (by simp)
  have hd := fun v => switch_deriv c cov hp P Q a e b g hx v
  refine (levelEta_d c cov hp P a e x u w).trans ?_
  refine Eq.trans ?_ (levelEta_d c cov hp Q b g (A x) _ _).symm
  rw [d_eta,d_eta,hd u,hd w,switch_eq c cov hp P Q a e b g hx]
  exact congrArg ((2:ℝ) * ·) (P.normalized_overlap Q c.choose h h₂ h₁ _ _).1

#print axioms levelXi_overlap
#print axioms levelEta_overlap
#print axioms levelEta_d_overlap
end PolarVolumes.Analytic.LinkIntegral

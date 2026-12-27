import Results.LevelMass

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ENNReal Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

open scoped IntermediateField
open Toric
variable [Nonempty ι] (F : Fan ι)

def MeasuredLink (r n : ℕ) : Prop :=
  LinkData c hp cov r n ∧
  (∃! ν : Measure (level c.choose), IsLevelVolume c cov hp ν) ∧
  ∀ ν : Measure (level c.choose), IsLevelVolume c cov hp ν →
    IsFiniteMeasure ν ∧
    ChartDensity (Section.potential_data cov c) hp ν ∧
    ν (omitted c.choose) = 0 ∧
    (ν univ).toReal / π^3 = 2 * F.polarArea z / 27 ∧
    IsIntegral ℚ ((ν univ).toReal / π^3) ∧
    Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = n ∧ n ≠ 2^(r-1)

include P in
theorem measured (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) (fg : AddMonoid.FG (lattice v)) {r n : ℕ}
    (hl : LinkData c hp cov r n) : MeasuredLink c cov hp F r n := by
  have hu := unique_level_volume c cov hp P fg
  refine ⟨hl,hu,?_⟩
  intro ν hν
  have eq := hu.unique hν (volume_local c cov hp P)
  subst ν
  obtain ⟨hfin,hm,hr⟩ := levelMeasure_mass c P F hv hz
  have hd := level_chart_density c cov hp P
  have hn := Section.omitted_level_null (Section.potential_data cov c) hp cov fg
    (levelMeasure c P) hd
  refine ⟨hfin,hd,hn,hr,?_⟩
  rw [hm]
  exact ⟨(hl.2.2.2.1 P).2.1,(hl.2.2.2.1 P).2.2,hl.2.2.2.2⟩

theorem pentagon_measured (hz : z ∈ interior PentagonGeometry.fan.body)
    (D : Label.Data PentagonToric.ray PentagonGeometry.fan z) :
    MeasuredLink (pentagon_chart hz D).1 Pentagon.covered
      ((ReebSlice.positive_iff _ _ GoodCone.Pentagon.dual_eq _).mpr hz)
      PentagonGeometry.fan 3 11 :=
  measured _ _ _ (Pentagon.patch 0) _ GoodCone.Pentagon.dual_eq hz pentagon_fg.1 (pentagon hz D)

theorem hexagon_measured (hz : z ∈ interior HexagonFan.fan.body)
    (D : Label.Data HexagonToric.ray HexagonFan.fan z) :
    MeasuredLink (hexagon_chart hz D).1 Hexagon.covered
      ((ReebSlice.positive_iff _ _ GoodCone.Hexagon.dual_eq _).mpr hz)
      HexagonFan.fan 2 3 :=
  measured _ _ _ (Hexagon.patch 0) _ GoodCone.Hexagon.dual_eq hz hexagon_fg.1 (hexagon hz D)

#print axioms pentagon_measured
#print axioms hexagon_measured
end PolarVolumes.Analytic.LinkIntegral

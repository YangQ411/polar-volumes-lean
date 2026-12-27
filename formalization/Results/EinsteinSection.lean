import Results.CoordinateRicci

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

open Levi.Kaehler


def EinsteinAtlas : Prop :=
  ∀ (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain),
  (∀ y w, ContDiff ℝ ∞ (fun x => levelMetric c cov hp P a e x y w)) ∧
  (∀ x u w, levelMetric c cov hp P a e x u w = levelMetric c cov hp P a e x w u) ∧
  (∀ x u, u ≠ 0 → 0 < levelMetric c cov hp P a e x u u) ∧
  (∀ (Q : Patch v) (b : U) (g : Coord ≃L[ℝ] Domain) (x : Domain),
    x ∈ valid c cov hp P Q a e b →
    let A := switch c cov hp P Q a e b g
    (∀ u w, levelMetric c cov hp P a e x u w =
      levelMetric c cov hp Q b g (A x) (fderiv ℝ A x u) (fderiv ℝ A x w)) ∧
    levelWeight c cov hp P a e x =
      |(fderiv ℝ A x).det| * levelWeight c cov hp Q b g (A x)) ∧
  (∀ x y w,
    (∃! B, RealizesCurvature c cov hp P a e x y w B) ∧
    ∀ B, RealizesCurvature c cov hp P a e x y w B →
      LinearMap.trace ℝ Domain B = 4 * levelMetric c cov hp P a e x y w) ∧
  (∀ x u,
    let t := liftChart c cov hp P a e x
    ReebAt (c.choose ∘ P.write) t u ↔ u = Complex.I • P.eulerField z t)

theorem einstein_atlas : EinsteinAtlas c cov hp := by
  intro P a e
  refine ⟨metric_smooth c cov hp P a e,metric_symmetric c cov hp P a e,metric_pos c cov hp P a e,
    ?_,coordinate_einstein c cov hp P a e,coordinate_reeb c cov hp P a e⟩
  intro Q b g x h
  exact ⟨metric_overlap c cov hp P Q a e b g h,levelWeight_overlap c cov hp P Q a e b g h⟩

variable [Nonempty ι] (F : Fan ι)

def EinsteinSection (r n : ℕ) : Prop := MeasuredLink c cov hp F r n ∧ EinsteinAtlas c cov hp

theorem pentagon_section (hz : z ∈ interior PentagonGeometry.fan.body)
    (D : Label.Data PentagonToric.ray PentagonGeometry.fan z) :
    EinsteinSection (pentagon_chart hz D).1 Pentagon.covered
      ((ReebSlice.positive_iff _ _ GoodCone.Pentagon.dual_eq _).mpr hz)
      PentagonGeometry.fan 3 11 :=
  ⟨pentagon_measured hz D,einstein_atlas _ _ _⟩

theorem hexagon_section (hz : z ∈ interior HexagonFan.fan.body)
    (D : Label.Data HexagonToric.ray HexagonFan.fan z) :
    EinsteinSection (hexagon_chart hz D).1 Hexagon.covered
      ((ReebSlice.positive_iff _ _ GoodCone.Hexagon.dual_eq _).mpr hz)
      HexagonFan.fan 2 3 :=
  ⟨hexagon_measured hz D,einstein_atlas _ _ _⟩

#print axioms pentagon_section
#print axioms hexagon_section
end PolarVolumes.Analytic.LinkIntegral
import Results.FieldAtlas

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


variable (e : Coord ≃L[ℝ] Domain)

def realization (x : Domain) : Domain ≃ₗ[ℝ]
    Kaehler.tangent (c.choose ∘ P.write) (liftChart c cov hp P a e x) :=
  (LinearEquiv.ofInjective (fderiv ℝ (liftChart c cov hp P a e) x).toLinearMap
    (lift_injective c cov hp P a e x)).trans (LinearEquiv.ofEq _ _ (lift_tangent c cov hp P a e x))

theorem realization_apply (x u : Domain) :
    (realization c cov hp P a e x u).val = fderiv ℝ (liftChart c cov hp P a e) x u := rfl

def RealizesCurvature (x y w : Domain) (B : Domain →ₗ[ℝ] Domain) : Prop :=
  let L := liftChart c cov hp P a e
  let D := fderiv ℝ L x
  let f := c.choose ∘ P.write
  ∀ (u : Domain) (X Y Z : W → W), X (L x) = D u → Y (L x) = D y → Z (L x) = D w →
    DifferentiableAt ℝ X (L x) → DifferentiableAt ℝ Y (L x) → ContDiffAt ℝ 2 Z (L x) →
    TangentAlong f L x Z →
    D (B u) = fieldCurve f (eulerMap (P.velocities z)) X Y Z (L x)

theorem coordinate_unique (x y w : Domain) {B C : Domain →ₗ[ℝ] Domain}
    (hB : RealizesCurvature c cov hp P a e x y w B)
    (hC : RealizesCurvature c cov hp P a e x y w C) : B = C := by
  have h := (level_einstein c cov hp P a e x).1
  apply LinearMap.ext
  intro u
  obtain ⟨X,ex,hX,_⟩ := h (realization c cov hp P a e x u)
  obtain ⟨Y,ey,hY,_⟩ := h (realization c cov hp P a e x y)
  obtain ⟨Z,ez,hZ,hT⟩ := h (realization c cov hp P a e x w)
  apply lift_injective c cov hp P a e x
  have a₁ := hX.differentiableAt (by simp)
  have a₂ := hY.differentiableAt (by simp)
  exact (hB u X Y Z ex ey ez a₁ a₂ hZ hT).trans (hC u X Y Z ex ey ez a₁ a₂ hZ hT).symm

theorem coordinate_einstein (x y w : Domain) :
    (∃! B, RealizesCurvature c cov hp P a e x y w B) ∧
    ∀ B, RealizesCurvature c cov hp P a e x y w B →
      LinearMap.trace ℝ Domain B = 4 * levelMetric c cov hp P a e x y w := by
  let R := realization c cov hp P a e x
  obtain ⟨B,hB,htr⟩ := (level_einstein c cov hp P a e x).2 (R y) (R w)
  have hc : RealizesCurvature c cov hp P a e x y w (R.symm.conj B) := by
    intro u X Y Z ex ey ez hX hY hZ hT
    change (R (R.symm (B (R u)))).val = _
    rw [R.apply_symm_apply]
    exact hB (R u) X Y Z ex ey ez hX hY hZ hT
  refine ⟨⟨_,hc,fun _ h => coordinate_unique c cov hp P a e x y w h hc⟩,?_⟩
  intro C hC
  rw [coordinate_unique c cov hp P a e x y w hC hc,LinearMap.trace_conj',htr]
  rfl

theorem coordinate_reeb (x : Domain) (u : W) :
    let t := liftChart c cov hp P a e x
    ReebAt (c.choose ∘ P.write) t u ↔ u = Complex.I • P.eulerField z t := by
  intro t
  have h := c.choose_spec.2.2.2.2.2 P
  have hs (s : W) (ht : s ∈ cylinder) := (h s ht).1
  have ht : t ∈ cylinder := lift_cyl c cov hp P a e x
  have hu := lift_unit c cov hp P a e x
  exact reeb_iff ((hs _ ht).of_le (by simp)) (h _ ht).2.2.2.2.2.1 _
    ((P.radial_df z _ hs c.choose_spec.2.2.1 _ ht).trans hu)
    (P.angular_df z _ hs c.choose_spec.2.1 _ ht)
    (P.chart_radial_metric z _ hs c.choose_spec.2.2.1 c.choose_spec.2.1 _ ht).1 _

#print axioms coordinate_einstein
#print axioms coordinate_reeb
end PolarVolumes.Analytic.LinkIntegral
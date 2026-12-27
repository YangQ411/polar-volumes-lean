import Results.Punctured
import Results.LinkSmooth
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace PolarVolumes.Reduction
open Set
open scoped Manifold ContDiff
open PentagonToric (Vec)

namespace Radial

variable {X Y H : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [ChartedSpace H Y]

/-- Transport an atlas along a specified homeomorphism. -/
@[instance_reducible]
def transport (H : Type) [TopologicalSpace H] [ChartedSpace H Y]
    (e : X ≃ₜ Y) : ChartedSpace H X where
  atlas := e.transOpenPartialHomeomorph '' atlas H Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H (e x))

theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : ModelWithCorners ℝ E H) [hy : IsManifold I ∞ Y] (e : X ≃ₜ Y) :
    letI := transport H e
    IsManifold I ∞ X := by
  let _ := transport H e
  refine { compatible := ?_ }
  rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact hy.compatible hf hg

abbrev LinkModel := Patch.Coord
abbrev ConeModel := ℝ × LinkModel

variable {ι : Type} [Fintype ι] (v : ι → Vec)

/-- Actual product coordinates are the log of the radius and the underlying link point. -/
def product : Punctured v ≃ₜ ℝ × Link v :=
  (radialProduct v).trans
    (Real.expOrderIso.toHomeomorph.symm.prodCongr (Homeomorph.refl (Link v)))

variable [ChartedSpace LinkModel (Link v)]

@[instance_reducible] def charts : ChartedSpace ConeModel (Punctured v) :=
  transport (ModelProd ℝ LinkModel) (product v)

theorem chart_formula (x y : Punctured v) :
    let _ := charts v
    chartAt ConeModel x y =
      (Real.log (radialProduct v y).1.val,
        chartAt LinkModel (radialProduct v x).2 (radialProduct v y).2) := by
  let _ := charts v
  rw [Real.log_of_pos (radialProduct v y).1.property]
  rfl

theorem punctured [IsManifold 𝓘(ℝ, LinkModel) ∞ (Link v)] :
    let _ := charts v
    IsManifold 𝓘(ℝ, ConeModel) ∞ (Punctured v) := by
  let _ := charts v
  rw [modelWithCornersSelf_prod]
  exact smooth (𝓘(ℝ,ℝ).prod 𝓘(ℝ,LinkModel)) (product v)

theorem dim : Module.finrank ℝ ConeModel = 6 := by
  simp [ConeModel,LinkModel,Patch.Coord,Module.finrank_prod,Complex.finrank_real_complex]


instance pentagonCharts : ChartedSpace ConeModel (Punctured PentagonToric.ray) :=
  charts _

instance hexagonCharts : ChartedSpace ConeModel (Punctured HexagonToric.ray) :=
  charts _

theorem pentagon_smooth : IsManifold 𝓘(ℝ, ConeModel) ∞ (Punctured PentagonToric.ray) := by
  let _ := Patch.pentagon_link
  exact punctured _

theorem hexagon_smooth : IsManifold 𝓘(ℝ, ConeModel) ∞ (Punctured HexagonToric.ray) := by
  let _ := Patch.hexagon_link
  exact punctured _

#print axioms chart_formula
#print axioms dim
#print axioms punctured
#print axioms pentagon_smooth
#print axioms hexagon_smooth
end Radial
end PolarVolumes.Reduction


import Results.HVolumeDensity
import Results.HAtlasLevel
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
    (e : Coord ≃L[ℝ] Domain)

/-- Evaluation on the global tangent representatives of the five chart vectors. -/
def intrinsicGram (A : Domain → Domain) (x : Domain) : Matrix Index Index ℝ :=
  let L := Intrinsic.levelLift c cov hp P a e (A x)
  let y := Intrinsic.point c cov hp P a e (A x)
  Matrix.of fun i j => Intrinsic.coneMetric c cov y
    (L (fderiv ℝ A x (frame i))) (L (fderiv ℝ A x (frame j)))

theorem intrinsicGram_eq (A : Domain → Domain) (x : Domain) :
    intrinsicGram c cov hp P a e A x = reparamGram c cov hp P a e A x := by
  ext i j
  exact Intrinsic.level_pull c cov hp P a e (A x) _ _

theorem intrinsicGram_pos (x : Domain) :
    (intrinsicGram c cov hp P a e id x).PosDef := by
  rw [intrinsicGram_eq,reparam_id]
  exact levelGram_pos c cov hp P a e x

theorem intrinsic_overlap (b : U) (g : Coord ≃L[ℝ] Domain) {x : Domain}
    (hx : x ∈ valid c cov hp P Q a e b) :
    let A := switch c cov hp P Q a e b g
    Real.sqrt (intrinsicGram c cov hp P a e id x).det =
      |(fderiv ℝ A x).det| * Real.sqrt (intrinsicGram c cov hp Q b g id (A x)).det := by
  intro A
  rw [intrinsicGram_eq,reparam_id,intrinsicGram_eq,reparam_id,← levelWeight_eq,← levelWeight_eq]
  exact levelWeight_overlap c cov hp P Q a e b g hx

/-- Characterization in terms of the cone metric restricted to the actual level tangent,
with no total volume appearing in the characterization. -/
theorem intrinsic_volume_iff (ν : Measure (level c.choose)) :
    RiemannianMeasure c cov hp ν ↔
      ∀ (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)
        (B : Set (level c.choose)), MeasurableSet B → B ⊆ (chart c cov hp P a).source →
        ∀ (A : Domain → Domain) (V : Set Domain), MeasurableSet V → InjOn A V →
          (∀ x ∈ V, DifferentiableAt ℝ A x) → A '' V = e '' (chart c cov hp P a '' B) →
          ν B = ∫⁻ x in V, ENNReal.ofReal (Real.sqrt (intrinsicGram c cov hp P a e A x).det) := by
  simp only [intrinsicGram_eq,RiemannianMeasure]

#print axioms intrinsic_volume_iff
#print axioms intrinsic_overlap

end PolarVolumes.Analytic.LinkIntegral

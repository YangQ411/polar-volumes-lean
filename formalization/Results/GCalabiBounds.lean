import Results.FMetricCompare
import Results.FCompactPoisson
import Results.CAtlasLimit
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace PathCompact
open Expo OpenPath Schauder

/-- Uniform local Laplacian and Lipschitz bounds on a fixed exponential chart.
Only solutions of the specified normalized second path are needed below. -/
def UniformLipII : Prop :=
  ∀ {V : Set Z4} {φ ρ : Z4 → ℝ} {f : ℕ → Z4 → ℝ} {t c : ℕ → ℝ} {m C : ℝ},
    IsOpen V → 0 < m → 0 < C →
    (∀ y ∈ V, ContDiffAt ℝ ∞ φ y ∧ ContDiffAt ℝ ∞ ρ y ∧
      0 < determinant (complexHess φ y)) →
    (∀ n, t n ∈ Icc (0:ℝ) 1) →
    (∀ n, ∀ y ∈ V, let H := complexHess (f n) y
      ContDiffAt ℝ ∞ (f n) y ∧ |f n y - φ y| ≤ C ∧
      m ≤ H.a ∧ m ≤ determinant H ∧ blockTrace H ≤ C ∧
      Real.log (determinant H) = Real.log (determinant (complexHess φ y)) +
        ρ y - 3*t n*(f n y - φ y) + c n) →
    ∀ x ∈ V, ∃ W ∈ 𝓝 x, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, BoundedLip W B (fullTrace (f n))

#print axioms UniformLipII
end PathCompact
end PolarVolumes.LocalLift

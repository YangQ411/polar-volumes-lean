import Corner
import OrbitWeights
import Axes
noncomputable section
open P3A P2B P4 P6 Module Submodule
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
structure Frame (d : Point X V) (b : E 3) where
  B : Splitting d.H d.K
  L : D →L[ℝ] V
  radial : L (1,0) = (-Complex.I) • d.v b
  complex : ∀ i : Bool, L (P5.insert i Complex.I) = Complex.I • L (P5.insert i 1)
  inject : ∀ (t : ℝ) (v : D), t • d.v (ivec B.w) + L v = 0 → t = 0 ∧ v = 0
  equiv : ∀ (h : Circle × Circle) (v : D),
    L (rot h v) = jet d.A d.p ((coordinates B).symm (1,h)) (L v)

end P3

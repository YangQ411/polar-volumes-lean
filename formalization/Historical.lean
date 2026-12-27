import Fwd.Quad
import Fwd.Forward
import Fwd.Intrinsic
import Fwd.SympHamilton
import Corner
import Tube
import OrbitCone

noncomputable section
namespace P3
open P2Q PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open LinkIntegral Dynamics ConeHessian Set Moment Comparison
open scoped Real ContDiff
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 50000
set_option synthInstance.maxHeartbeats 900000

theorem historical (i : K) (x : Domain) (s : Space) :
    ChartTorus DQ gQ xiQ etaQ actQ ![-4 + Real.sqrt 13,0,3] ∧
    (radians s = 0 ↔ ∀ j, ∃ n : ℤ, s j = 2*π*n) ∧
    (∀ r : ℝ, 0 < r →
      Fwd.Symp.mu chartData i.1 (direction chosenCenter)
        (radiusLift chartData covered positive i.1 i.2 modelEquiv (r,x)) = r^2/2) ∧
    ∀ (y : W), y ∈ cylinder → ∀ u : W,
      fderiv ℝ (Fwd.Symp.mu chartData i.1 s) y u =
        Levi.normalizedOmega (chartData.choose ∘ i.1.write) y ![u,Complex.I • trialField i.1 s y] := by
  exact ⟨qTorus,radians_period s,fun _ hr =>
    Fwd.Symp.radial_reeb chartData covered positive i.1 i.2 modelEquiv x hr,
    fun y hy => (Fwd.Symp.hamiltonian chartData i.1 s y hy).2⟩

#check historical
#print axioms historical
#check Fwd.LinkMetric
#check Fwd.Warp.Input
#check Fwd.coneDictionary
#check Fwd.realize
#check Fwd.GeometricDegree
#check Fwd.attainment
#check Fwd.Small.openCover
#check Fwd.quadIntrinsic
#check P2Q.qJReeb
#check P2Q.coneQ
#check P2Q.radiusQ
#check Fwd.Symp.hamiltonian
#check Fwd.Symp.radial_reeb
#check IsProperMap.convex_range_of_isConvexChart
#check IsProperMap.isPreconnected_preimage_singleton_of_isConvexChart
end P3

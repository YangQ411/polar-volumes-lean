import Results.ERatioBranch
noncomputable section
namespace PolarVolumes.Lifted
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxSize 14000
set_option maxHeartbeats 340000

variable {X K V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace K] [DiscreteTopology K] {w : K → K → ℝ} {p : K → V}

theorem ratio_flow (L : X →L[ℝ] X0 w p)
    (Q : QuadraticMap X (X0 w p)) (i : X →L[ℝ] X0 w p)
    (n : X →L[ℝ] ℝ) (a b : X0 w p) (r s : ℝ)
    (B : (X × ℝ) ≃L[ℝ] (X0 w p × ℝ))
    (hb : ∀ u d, B (u,d) = (L u + r • i u - d • a,n u)) :
    ∃ u, flowData (pathResidual (ratioLog L Q) i n a b r s) n b B u := by
  have hd := ratio_data (X:=X) (w:=w) (p:=p) L Q
  have hc := flow_data (X:=X) (Y:=X0 w p) L (ratioLog L Q) i n a b r s hd B hb
  exact hc

#print axioms ratio_flow
end PolarVolumes.Lifted

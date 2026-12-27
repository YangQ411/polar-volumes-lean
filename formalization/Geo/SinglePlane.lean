import Geo.Spin
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ} {e : OpenPartialHomeomorph X V}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

namespace Extend
variable (a : RawSide d) [IsManifold 𝓘(ℝ,V) ∞ X] (q : Reps d b M a.e)
omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℝ,V) ∞ X] in
theorem skew (x) (h : x ∈ a.e.target) (v w : V) :
    q.form x v w = -q.form x w v := by
  have hh := (q.data x h).skew v w
  rwa [q.point,q.omega] at hh
omit [IsManifold 𝓘(ℝ,V) ∞ X] in
theorem pos (h : (0:V) ∈ a.e.target) :
    q.form 0 (leg a 1) (leg a Complex.I) > 0 := by
  have k := (q.data _ h).compat (leg a 1) (leg a Complex.I)
  have hi : leg a Complex.I = (q.data _ h).J (leg a 1) := by
    rw [q.complex,leg_val,leg_val]
    change (a.W Complex.I : V) = ((Complex.I • a.W 1 : d.W) : V)
    rw [←map_smul]; simp
  rw [q.point,q.omega,hi,(q.data _ h).iso] at k
  rw [hi,k]
  exact (q.data _ h).positive _ (leg_ne a)
def obs (a : RawSide d) (M : X → P6.Dual) (v : sideDisk) := M (disk (slice a.F) a.e v) (normal a)
variable [T2Space X] [ConnectedSpace X] [ContinuousSMul T X] [FaithfulSMul T X]
include q in
theorem plane (hR : 0 < a.R) : Nonempty (Single.Plane a.R (obs a M)) := by
  classical
  let S := leg a
  let L := slice a.F
  let B := fun v => ((ContinuousLinearMap.compL ℝ ℂ V ℝ).flip S).comp ((q.form (L v)).comp S)
  let α := fun v => if h : L v ∈ a.e.target then
    (1/2:ℝ) • (((q.form (L v)) ((q.data _ h).R (L v))).comp S) else 0
  have hm : MapsTo L (Metric.ball 0 a.R) a.e.target := a.near
  have h0 := hm (Metric.mem_ball_self hR)
  rw [map_zero] at h0
  have dd (v) (hv : v ∈ Metric.ball 0 a.R) :
      HasFDerivAt (obs a M) ((-q.form (L v) ((q.data _ (hm hv)).X (normal a) (L v))).comp L) v :=
    (q.localDerivative (hm hv) (normal a)).comp v L.hasFDerivAt
  refine ⟨⟨B,α,?_,?_,?_,?_,?_,?_⟩⟩
  · exact contDiffOn_const.clm_comp
      ((q.smooth.comp L.contDiff.contDiffOn hm).clm_comp contDiffOn_const)
  · exact fun v hv z w => skew a q _ (hm hv) (S z) (S w)
  · change 0 < q.form (L 0) (S 1) (S Complex.I)
    rw [map_zero]
    exact pos a q h0
  · exact fun v hv => (dd v hv).differentiableAt.differentiableWithinAt
  · intro v hv
    have hg := (q.eval _ (hm hv) (normal a)).eq_of_nhds
    change M (a.e.symm (L v)) (normal a) = _
    rw [← hg,ConeData.mu,q.omega]
    dsimp only [α]
    rw [dite_eq_left (hm hv)]
    dsimp only [L] at *
    rw [angular a q v (a.near hv)]
    rfl
  · intro v hv z
    rw [(dd v hv).fderiv,ContinuousLinearMap.comp_apply,neg_apply]
    dsimp only [L] at *
    rw [angular a q v (a.near hv),←leg_eq,skew a q _ (a.near hv),neg_neg]
    rfl
end Extend
end Geo
#print axioms Geo.Extend.plane

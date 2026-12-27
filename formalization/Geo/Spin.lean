import Geo.Single
import Geo.ExtendAll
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
variable (a : RawSide d)
def normal := ivec (a.B.U (1,0))
theorem normal_orbit (t : ℝ) :
    P2B.orbit (normal a) t = (S1 a.B).symm (1,Circle.exp t) := by
  change expV (t • ivec (a.B.U (1,0))) = _
  rw [side_snd,← a.B.circle_eq,← expV_zero, a.B.exp_eq,a.B.real_eq]
  simp
theorem spin (v : sideDisk) :
    HasDerivAt (fun t => rot1 (Circle.exp t) v) (Single.insert (Complex.I * v.2)) 0 := by
  have hd (z : ℂ) : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ) * z) (Complex.I * z) 0 := by
    simpa [Circle.coe_exp] using
      (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const z)
  exact (hasDerivAt_const _ v.1).prodMk (hd v.2)
def leg : ℂ →L[ℝ] V := (slice a.F).comp (ContinuousLinearMap.inr ℝ (E 2) ℂ)
theorem leg_eq (z : ℂ) : leg a z = slice a.F (Single.insert z) := rfl
theorem leg_val (z : ℂ) : leg a z = (a.W z : V) := by
  rw [leg_eq,slice_eq,Single.insert,a.formula]
  simp [show ((0:ℝ), (0:E 2)) = 0 from rfl]
theorem leg_ne : leg a 1 ≠ 0 := by
  rw [leg_val]
  exact fun h => one_ne_zero (a.W.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero a.W)).symm)))
variable [IsManifold 𝓘(ℝ,V) ∞ X] (q : Reps d b M a.e)
include q in
theorem angular (v : sideDisk) (h : slice a.F v ∈ a.e.target) :
    (q.data _ h).X (normal a) (slice a.F v) = leg a (Complex.I * v.2) := by
  have vel := (q.data _ h).orbit (normal a)
  rw [q.point] at vel
  have hd := (slice a.F).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (spin v)
  have mem : ∀ᶠ t in 𝓝 (0 : ℝ), slice a.F (rot1 (Circle.exp t) v) ∈ a.e.target :=
    hd.continuousAt (a.e.open_target.mem_nhds (by simpa [Function.comp_def,rot1] using h))
  apply vel.unique
  apply hd.congr_of_eventuallyEq
  apply (q.action _ h (normal a)).trans
  filter_upwards [mem] with t ht
  change a.e (P2B.orbit (normal a) t • disk (slice a.F) a.e v) = _
  rw [normal_orbit, ← side_rotate a.B a.F a.rotation a.linear _ v h,disk,a.e.right_inv ht]
  rfl
end Extend
end Geo
#print axioms Geo.Extend.angular

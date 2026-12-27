import Fields
import StraightAxes
open P3A P2B P4 P6 Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Point X V} {b : E 3} {M : X → P6.Dual} {e : OpenPartialHomeomorph X V}

def slot (a : Frame d b) (i : Bool) : ℂ →L[ℝ] V :=
  a.L.comp (if i then (0 : ℂ →L[ℝ] ℝ).prod ((1 : ℂ →L[ℝ] ℂ).prod 0)
    else (0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℂ).prod 1))

theorem slot_eq (a : Frame d b) (i : Bool) (z : ℂ) : slot a i z = a.L (P5.insert i z) := by
  cases i <;> rfl

theorem slot_ne (a : Frame d b) (i : Bool) : slot a i 1 ≠ 0 := by
  rw [slot_eq]
  intro eq
  have h := (a.inject 0 _ (by rw [zero_smul,zero_add,eq])).2
  cases i <;> simp [P5.insert] at h

variable (q : Fields d b M e) (a : Frame d b)
theorem Fields.skew (x) (h : x ∈ e.target) (v w : V) :
    q.form x v w = -q.form x w v := by
  have hh := (q.data x h).skew v w
  rwa [q.point,q.omega] at hh

theorem Fields.pos (h : (0:V) ∈ e.target) (i : Bool) :
    q.form 0 (slot a i 1) (slot a i Complex.I) > 0 := by
  have k := (q.data _ h).compat (slot a i 1) (slot a i Complex.I)
  have hi : slot a i Complex.I = (q.data _ h).J (slot a i 1) := by
    rw [q.complex,slot_eq,slot_eq,a.complex]
  rw [q.point,q.omega,hi,(q.data _ h).iso] at k
  rw [hi,k]
  exact (q.data _ h).positive _ (slot_ne a i)

include q in
theorem Fields.rad (h : (0:V) ∈ e.target) :
    fderiv ℝ (fun v => M (disk a e v) b) P4.center (1,0) = 1 := by
  have hh : lin a P4.center ∈ e.target := by rwa [lin_zero]
  rw [(q.dmu a b hh).fderiv,ContinuousLinearMap.comp_apply,neg_apply,
    a.radial]
  simp only [lin_zero]
  rw [q.base,← q.omega _ h]
  have hr := (q.data _ h).reeb
  rw [q.point,q.reeb,q.base] at hr
  have he := (q.data _ h).compat (d.v b) ((-Complex.I) • d.v b)
  rw [q.point] at he
  rw [he,neg_smul,← q.complex h,hr,(q.data _ h).complex,map_neg,
    neg_neg,map_neg,map_neg,neg_apply,neg_neg]
  have hn := (q.data _ h).normR
  rw [q.point,q.unit,one_pow] at hn
  exact hn

theorem smooth_lin (a : Frame d b) : ContDiff ℝ ∞ (lin a) :=
  a.L.contDiff.comp (contDiff_id.sub contDiff_const)


set_option maxHeartbeats 1800000
include q in
theorem plane (i : Bool) {R : ℝ} (hR : 0 < R)
    (hm : MapsTo (lin a) (Metric.ball P4.center R) e.target)
    (ang : ∀ v, ∀ h : lin a v ∈ e.target, (q.data _ h).X (gen a i) (lin a v) =
      a.L (P5.insert i (Complex.I * P5.axis i v))) :
    Nonempty (P5.Plane i R (fun v => M (disk a e v) (gen a i))) := by
  classical
  let S := slot a i
  let B := fun v => ((ContinuousLinearMap.compL ℝ ℂ V ℝ).flip S).comp
    ((q.form (lin a v)).comp S)
  let α := fun v => if h : lin a v ∈ e.target then
    (1/2:ℝ) • (((q.form (lin a v)) ((q.data _ h).R (lin a v))).comp S) else 0
  have h0 := hm (Metric.mem_ball_self hR)
  rw [lin_zero] at h0
  refine ⟨⟨B,α,?_,?_,?_,?_,?_,?_⟩⟩
  · exact contDiffOn_const.clm_comp
      ((q.smooth.comp (smooth_lin a).contDiffOn hm).clm_comp contDiffOn_const)
  · exact fun v hv z w => q.skew _ (hm hv) (S z) (S w)
  · change 0 < q.form (lin a P4.center) (S 1) (S Complex.I)
    rw [lin_zero]
    exact q.pos a h0 i
  · exact fun v hv => (q.dmu a _ (hm hv)).differentiableAt.differentiableWithinAt
  · intro v hv
    have hg := (q.eval _ (hm hv) (gen a i)).eq_of_nhds
    dsimp [disk,α,S]
    rw [dite_eq_left (hm hv),← hg,ConeData.mu,q.omega,ang]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,slot_eq]
  · intro v hv z
    rw [(q.dmu a _ (hm hv)).fderiv,ContinuousLinearMap.comp_apply,neg_apply,ang,← slot_eq,
      ← slot_eq, q.skew _ (hm hv),neg_neg]
    rfl

#print axioms plane
end P3

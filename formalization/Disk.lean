import Linear
import Frame
import OrbitDual
open P3A P2B P4 P6 Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]

variable {d : Point X V} {b : E 3} {M : X → P6.Dual} {e : OpenPartialHomeomorph X V}
def lin (a : Frame d b) (v : D) := a.L (v - P4.center)
def disk (a : Frame d b) (e : OpenPartialHomeomorph X V) (v : D) := e.symm (lin a v)
@[simp] theorem lin_zero (a : Frame d b) : lin a P4.center = 0 := by simp [lin]
theorem disk_zero (a : Frame d b) (he : Good d.p e) : disk a e P4.center = d.p := by
  rw [disk,lin_zero,← he.zero,e.left_inv he.mem]

def Linearizes (a : Frame d b) (e : OpenPartialHomeomorph X V) : Prop :=
  ∀ h : K2, ∀ y ∈ e.source, emb2 (coordinates a.B) h • y ∈ e.source ∧
    e (emb2 (coordinates a.B) h • y) = jet d.A d.p (emb2 (coordinates a.B) h) (e y)

theorem near (a : Frame d b) (he : Good d.p e) :
    ∃ R : ℝ, 0 < R ∧ MapsTo (lin a) (Metric.ball P4.center R) e.target := by
  have c : Continuous (lin a) := a.L.continuous.comp (continuous_id.sub continuous_const)
  exact Metric.mem_nhds_iff.mp ((e.open_target.preimage c).mem_nhds
    (show P4.center ∈ lin a ⁻¹' e.target by
      rw [mem_preimage,lin_zero,← he.zero]; exact e.map_source he.mem))

theorem rotate_disk (a : Frame d b) (ha : Linearizes a e)
    (h : K2) (v : D) (hv : lin a v ∈ e.target) :
    disk a e (rot h v) = (coordinates a.B).symm (1,h) • disk a e v := by
  have hh := ha h _ (e.map_target hv)
  have eq : rot h v - P4.center = rot h (v - P4.center) := by simp [rot,P4.center]
  rw [disk,lin,eq,a.equiv]
  rw [e.right_inv hv] at hh
  exact (congrArg e.symm hh.2.symm).trans (e.left_inv hh.1)

#print axioms rotate_disk
end P3

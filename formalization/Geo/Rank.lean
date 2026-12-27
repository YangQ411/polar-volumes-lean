import Corner

noncomputable section
open Set P2B P3A Module Submodule Filter Topology
namespace Geo
open P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- Action and tangent data in a complex orthonormal frame at the tested
point only. The other chart targets may be arbitrary open subsets. -/
structure Base (X V : Type*) [TopologicalSpace X] [MulAction T X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] where
  A : Atlas T X V
  p : X
  dim : finrank ℂ V = 3
  v : E 3 →ₗ[ℝ] V
  velocity : ∀ u, HasDerivAt (fun t => A.c p (P2B.orbit u t • p)) (v u) 0
  metric : ∀ h : MulAction.stabilizer T p, ∀ x, ‖jet A p h.val x‖ = ‖x‖
  complex : ∀ h : MulAction.stabilizer T p, ∀ (z : ℂ) x,
      jet A p h.val (z • x) = z • jet A p h.val x

namespace Base
variable (d : Base X V)
abbrev H := MulAction.stabilizer T d.p
abbrev K := LinearMap.ker d.v

abbrev L := Submodule.span ℂ (Set.range d.v)
abbrev W := d.Lᗮ
def isotropic := ∀ u v, (inner ℂ (d.v u) (d.v v)).im = 0

def point (hr : finrank ℝ d.K = 2) : P3.Point X V :=
  ⟨d.A,d.p,d.dim,d.v,hr,d.velocity,d.metric,d.complex⟩

theorem infinitesimal (u : E 3) : u ∈ d.K ↔ ∀ t : ℝ, P2B.orbit u t ∈ d.H := by
  have hh := d.velocity u
  constructor
  · intro hu
    rw [show d.v u = 0 from hu] at hh
    exact zeroSpeed d.A d.p u hh
  · intro fix
    have eq : (fun t => d.A.c d.p (P2B.orbit u t • d.p)) =
        (fun _ : ℝ => d.A.c d.p d.p) :=
      funext fun t => congrArg (d.A.c d.p) (show P2B.orbit u t • d.p = d.p from fix t)
    rw [eq] at hh
    exact hh.unique (hasDerivAt_const _ _)


theorem ranks (b : E 3) (hb : d.v b ≠ 0) :
    finrank ℝ (LinearMap.range d.v) + finrank ℝ d.K = 3 ∧
    (finrank ℝ d.K = 0 ∨ finrank ℝ d.K = 1 ∨ finrank ℝ d.K = 2) := by
  have ht := d.v.finrank_range_add_finrank_ker
  rw [show finrank ℝ (E 3) = 3 by simp [E]] at ht
  have hn : LinearMap.range d.v ≠ ⊥ := fun h => hb (by
    have hh : d.v b ∈ LinearMap.range d.v := ⟨b,rfl⟩
    rwa [h,Submodule.mem_bot] at hh)
  have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
  simp only [finrank_bot] at pos
  unfold K
  exact ⟨ht,by omega⟩

end Base
end Geo

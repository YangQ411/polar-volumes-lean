import WeightsOrbit
import WeightsSystem
import Moment

noncomputable section
open Set P2B P3A Module Submodule Filter Topology
namespace P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- Action and tangent data in a complex orthonormal frame at the tested
point only. The other chart targets may be arbitrary open subsets. -/
structure Point (X V : Type*) [TopologicalSpace X] [MulAction T X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V] where
  A : Atlas T X V
  p : X
  dim : finrank ℂ V = 3
  v : E 3 →ₗ[ℝ] V
  rank : finrank ℝ (LinearMap.ker v) = 2
  velocity : ∀ u, HasDerivAt (fun t => A.c p (P2B.orbit u t • p)) (v u) 0
  metric : ∀ h : MulAction.stabilizer T p, ∀ x, ‖jet A p h.val x‖ = ‖x‖
  complex : ∀ h : MulAction.stabilizer T p, ∀ (z : ℂ) x,
      jet A p h.val (z • x) = z • jet A p h.val x

namespace Point
variable (d : Point X V)
abbrev H := MulAction.stabilizer T d.p
abbrev K := LinearMap.ker d.v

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

set_option maxHeartbeats 2000000
theorem corner (b : E 3) (hb : d.v b ≠ 0) :
    let W := (ℂ ∙ d.v b)ᗮ
    finrank ℝ (LinearMap.range d.v) = 1 ∧ finrank ℂ W = 2 ∧
    ConnectedSpace d.H ∧ ∃ (D : d.H → W ≃ₗᵢ[ℂ] W) (L : Submodule ℂ W)
      (B : Splitting d.H d.K),
      (∀ h x, (D h x : V) = jet d.A d.p h.val x) ∧
      (∀ h, (∀ x, D h x = x) → h = 1) ∧
      finrank ℂ L = 1 ∧ finrank ℂ Lᗮ = 1 ∧
      (∀ h x, x ∈ L → D h x = (B.e h 0 : ℂ) • x) ∧
      (∀ h x, x ∈ Lᗮ → D h x = (B.e h 1 : ℂ) • x) ∧
      ∀ i, Primitive (B.U (0,coordZ i)) ∧
        ∀ t, (axis B.e i (Circle.exp t)).val = wind (B.U (0,coordZ i)) t := by
  have r := d.v.finrank_range_add_finrank_ker
  rw [d.rank,show finrank ℝ (E 3) = 3 by simp [E]] at r
  obtain ⟨wd,D,hd,hm,hc,hf⟩ := normal d.A d.p d.dim b (d.v b) hb (d.velocity b) d.metric d.complex
  have inc (x : d.K) : expV (x : E 3) ∈ d.H := by
    have j := (d.infinitesimal x).mp x.property 1
    have eq : P2B.orbit x 1 = expV (x : E 3) := by funext i; simp [P2B.orbit,expV]
    rwa [eq] at j
  letI : CompactSpace d.H := isCompact_iff_compactSpace.mp (compactStab (G:=T) d.p)
  obtain ⟨cc,L,B,l,r',a,b'⟩ := fromUnitary D hm hc wd hf d.rank inc
  exact ⟨by omega,wd,cc,D,L,B,hd,hf,l,r',a,b',B.axis_primitive⟩

end Point
#check Point.corner
#print axioms Point.corner
#check Point.infinitesimal
#print axioms Point.infinitesimal
end P3

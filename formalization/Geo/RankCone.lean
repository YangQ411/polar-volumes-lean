import Geo.RankSide

noncomputable section
open Set P2B P3A Module Submodule Filter Topology
namespace Geo
open P3
variable {X V : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [MulAction T X] [ContinuousSMul T X] [FaithfulSMul T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

namespace Base
variable (d : Base X V)

set_option maxHeartbeats 2000000

variable (C : P3.ConeData V) (b : E 3)

/-- Tensor identifications at the tested cone point in its unitary chart.
These equations are independent of the stabilizer and of orbit type. -/
structure Adapted : Prop where
  generator : C.b = b
  velocity : ∀ u, C.X u C.x = d.v u
  metric : ∀ x y, C.G x y = (inner ℂ x y).re
  complex : ∀ x, C.J x = Complex.I • x

theorem actual (a : d.Adapted C b) : d.isotropic ∧ d.v b ≠ 0 := by
  constructor
  · intro u v
    have ht := (C.localMoment u v).2.2.2.2.2
    rw [a.velocity,a.velocity,C.compat,a.metric,a.complex,inner_smul_left] at ht
    change ((starRingEnd ℂ) Complex.I * inner ℂ (d.v u) (d.v v)).re = 0 at ht
    simpa using ht
  · have ht := C.reeb
    rw [a.generator,a.velocity] at ht
    have h := C.normR
    rw [← C.iso,← ht] at h
    intro hz
    rw [hz,map_zero] at h
    exact (pow_ne_zero 2 C.pos.ne') h.symm

theorem classified (a : d.Adapted C b) :
    finrank ℝ (LinearMap.range d.v) + finrank ℝ d.K = 3 ∧
    (finrank ℝ d.K = 0 ∨ finrank ℝ d.K = 1 ∨ finrank ℝ d.K = 2) :=
  d.ranks b (d.actual C b a).2

/-- Evaluation on minus-J times a complementary orbit vector recovers
the real Gram pairing, with no integrality condition on b. -/
theorem moment_pair (a : d.Adapted C b) (u w : E 3) :
    fderiv ℝ (C.mu u) C.x ((-Complex.I) • d.v w) = C.G (d.v u) (d.v w) := by
  rw [(C.localMoment u w).2.2.2.1,a.velocity,neg_smul,← a.complex,map_neg,map_neg,
    neg_apply,neg_neg,C.iso]

theorem moment_line (a : d.Adapted C b) (u : E 3) (z : V) (hz : z ∈ d.W) :
    fderiv ℝ (C.mu u) C.x z = 0 := by
  have hu : d.v u ∈ d.L := Submodule.subset_span (Set.mem_range_self u)
  have he := (mem_orthogonal d.L _).mp hz (Complex.I • d.v u) (d.L.smul_mem _ hu)
  rw [(C.localMoment u u).2.2.2.1,a.velocity,map_neg,neg_apply,a.metric,a.complex,he]
  simp

end Base

theorem gram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : P3.ConeData V) {n : ℕ} (P : E n →L[ℝ] V) (hi : Function.Injective P) :
    ∃ G : E n ≃L[ℝ] (E n →L[ℝ] ℝ), ∀ y x, G y x = C.G (P x) (P y) := by
  let L : E n →ₗ[ℝ] (E n →L[ℝ] ℝ) :=
    { toFun := fun y => (C.G.flip (P y)).comp P
      map_add' := by
        intro x y
        ext z
        simp
      map_smul' := by
        intro r x
        ext z
        simp }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    by_contra h
    have hn := C.positive (P y) (fun e => h (hi (e.trans (map_zero P).symm)))
    exact hn.ne' (DFunLike.congr_fun hy y)
  have hd : finrank ℝ (E n) = finrank ℝ (E n →L[ℝ] ℝ) := by
    let e : (E n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,Module.finrank_linearMap]
    simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L) hd).mp inj
  exact ⟨(LinearEquiv.ofBijective L ⟨inj,hs⟩).toContinuousLinearEquiv,fun _ _ => rfl⟩

end Geo

import Results.EnergyTests
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area Set Filter Linearization.Model
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 300000

theorem partition_test {K : Set Plane} {I : Type} (hk : IsCompact K)
    (s : I → Set Plane) (ho : ∀ i, IsOpen (s i)) (hm : K ⊆ ⋃ i, s i) (θ : tests) :
    ∃ (M : Type) (_ : Fintype M) (i : M → I) (p : M → tests),
      (∀ j, tsupport (p j).val ⊆ s (i j)) ∧
      ∀ q ∈ K, θ.val =ᶠ[𝓝 q] (fun y => ∑ j, (p j).val y) := by
  classical
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover s ho hm
  let U := fun j : t => s j.val
  have hu : K ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨h,hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,h⟩,hx⟩
  obtain ⟨V,hV,hKV,hVU,_⟩ :=
    exists_open_between_and_isCompact_closure hk (isOpen_iUnion (f:=U) fun j : t => ho j.val) hu
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Plane) isClosed_closure U (fun j => ho j.val) hVU
  let p : t → tests := fun j =>
    ⟨fun y => φ j y * θ.val y, (contMDiff_iff_contDiff.mp (φ j).contMDiff).mul (tests_smooth θ)⟩
  refine ⟨t,inferInstance,Subtype.val,p,fun j => tsupport_mul_subset_left.trans (hφ j),?_⟩
  intro q hq
  filter_upwards [hV.mem_nhds (hKV hq)] with y hy
  have h := φ.sum_eq_one (subset_closure hy)
  rw [finsum_eq_sum_of_fintype] at h
  change θ.val y = ∑ j : t, φ j y * θ.val y
  rw [← Finset.sum_mul,h,one_mul]

#print axioms partition_test
end PolarVolumes.LocalLift.Sobolev

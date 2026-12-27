import Geo.TubeGerm
import Geo.Coordinates
import Geo.SinglePlane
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
variable [IsManifold 𝓘(ℝ,V) ∞ X] [CompleteSpace V] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [ConnectedSpace X]
  [ContinuousSMul T X] [FaithfulSMul T X] {Y : Type*} [TopologicalSpace Y]
  [MulAction T Y] [ContinuousSMul T Y] {i : Y → X} {y : Y}

open Extend

theorem sideModel (c : AtUnit d b M r) (hr : finrank ℝ d.K = 1) (a : Level i M b)
    (hy : d.p = i y) :
    ∃ (B : SideSplit d.H d.K) (σ : sideDisk → X) (R : ℝ)
      (Φ : PartialDiffeomorph Extend.sideModel 𝓘(ℝ,V) (K2 × sideDisk) X ∞)
      (q : Germ (M ∘ i) b y),
      σ (along B (M (i y)),0) = i y ∧
      P4.IsTube (S1 B) σ rot1 (along B (M (i y)),0) R Φ ∧
      (∀ x ∈ Φ.source, along B (M (Φ x)) = x.2.1 ∧
        M (Φ x) (ivec (B.U (1,0))) = ‖x.2.2‖^2/2) ∧
      q.W = {B.U (1,0)} ∧ q.U ⊆ i ⁻¹' Φ.target := by
  obtain ⟨u⟩ := rawSide c hr
  obtain ⟨j⟩ := plane u (c.tensors _ u.good) u.tube.pos
  obtain ⟨ρ,hρ,le,f,sm,pos,fac⟩ := Single.normalize u.tube.pos j
  obtain ⟨σ,R,Φ,hσ,h,read⟩ := sideNormal c u hρ le f sm pos fac
  have eq : sideChange u M f 0 = (along u.B (M (i y)),0) := by
    rw [side_center]
    change (along u.B (M (disk (Extend.slice u.F) u.e 0)),(0:ℂ)) = _
    rw [Extend.disk_zero _ u.good,hy]
  rw [eq] at hσ h
  let n := u.B.U (1,0)
  have hz : M (i y) (ivec n) = 0 := by rw [←hy]; exact c.level_zero _ u.B.member
  have nr : ∀ x ∈ Φ.source, along u.B (M (Φ x)) = x.2.1 ∧ M (Φ x) (ivec n) = ‖x.2.2‖^2/2 := read
  let ray := fun v : P6.Dual => (along u.B v,(Real.sqrt (2 * v (ivec n)) : ℂ))
  have ct : Continuous ray := (along_cont _).prodMk (by fun_prop)
  have he : ray (M (i y)) = (along u.B (M (i y)),(0:ℂ)) := by simp [ray,hz]
  have hg := tubeGerm a h (hσ.trans hy) {n}
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; exact ⟨u.B.primitive,hz,rfl⟩)
    (by
      intro x hx m hm
      rw [Finset.mem_singleton.mp hm,(nr _ hx).2]
      positivity)
    (by
      intro x hx z hzz heq
      have h1 := (nr _ hx).1.symm.trans ((congrArg (along u.B) heq).trans (nr _ hzz).1)
      have h2 : P6.energy x.2.2 = P6.energy z.2.2 :=
        (nr _ hx).2.symm.trans ((congrArg (fun v : P6.Dual => v (ivec n)) heq).trans (nr _ hzz).2)
      obtain ⟨t,ht⟩ := P6.rotate h2
      exact ⟨t,Prod.ext h1 ht⟩)
    ray ct he (by
      intro v hv hx
      apply along_ext u.B (nr _ hx).1
      exact (nr _ hx).2.trans (P6.energy_root (hv n (Finset.mem_singleton_self _))))
  obtain ⟨q,hq,hu⟩ := hg
  exact ⟨u.B,σ,R,Φ,q,hσ.trans hy,h,read,hq,hu⟩
end Geo
#print axioms Geo.sideModel

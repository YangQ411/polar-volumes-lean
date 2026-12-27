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

theorem freeModel (c : AtUnit d b M r) (hr : finrank ℝ d.K = 0) (a : Level i M b)
    (hy : d.p = i y) :
    d.H = ⊥ ∧ ∃ (σ : E 3 → X) (R : ℝ)
      (Φ : PartialDiffeomorph Extend.freeModel 𝓘(ℝ,V) (P6.Tor × E 3) X ∞)
      (q : Germ (M ∘ i) b y),
      σ (coords (M (i y))) = i y ∧
      P4.IsTube S0 σ rot0 (coords (M (i y))) R Φ ∧
      (∀ x ∈ Φ.source, coords (M (Φ x)) = x.2) ∧
      q.W = ∅ ∧ q.U ⊆ i ⁻¹' Φ.target := by
  obtain ⟨u⟩ := rawFree c hr
  obtain ⟨σ,R,Φ,hσ,h,read⟩ := freeNormal c u
  have eq : freeRead u M 0 = coords (M (i y)) := by
    change coords (M (disk (Extend.slice u.F) u.e 0)) = _
    rw [Extend.disk_zero _ u.good,hy]
  rw [eq] at hσ h
  have nr : ∀ x ∈ Φ.source, coords (M (Φ x)) = x.2 := read
  have hg := tubeGerm a h (hσ.trans hy) ∅ (by simp) (by simp [positive])
    (by
      intro x hx z hz he
      exact ⟨(),(nr _ hx).symm.trans ((congrArg coords he).trans (nr _ hz))⟩)
    coords coordinates_cont rfl (fun _ _ hv => coordinates_ext (nr _ hv))
  obtain ⟨q,hq,hu⟩ := hg
  exact ⟨u.free,σ,R,Φ,q,hσ.trans hy,h,read,hq,hu⟩
end Geo
#print axioms Geo.freeModel

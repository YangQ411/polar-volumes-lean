import Geo.RankFrame
import Geo.RankCone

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


theorem dualGram (a : d.Adapted C b) {n : ℕ} (u : E n →ₗ[ℝ] E 3)
    (hi : Function.Injective (fun x => d.v (u x))) :
    ∃ G : E n ≃L[ℝ] (E n →L[ℝ] ℝ), ∀ (y x : E n) (z : V), z ∈ d.W →
      fderiv ℝ (C.mu (u x)) C.x ((-Complex.I) • d.v (u y) + z) = G y x := by
  obtain ⟨G,hG⟩ := gram C (d.v.comp u).toContinuousLinearMap hi
  refine ⟨G,?_⟩
  intro y x z hz
  rw [map_add,d.moment_pair C b a,d.moment_line C b a _ _ hz,add_zero,hG]
  rfl

theorem sideGram (a : d.Adapted C b) (hr : finrank ℝ d.K = 1) (B : SideSplit d.H d.K) :
    ∃ G : E 2 ≃L[ℝ] (E 2 →L[ℝ] ℝ), ∀ (y x : E 2) (z : V), z ∈ d.W →
      fderiv ℝ (C.mu (B.A (0,x))) C.x ((-Complex.I) • d.v (B.A (0,y)) + z) = G y x := by
  obtain ⟨P,hP⟩ := d.sideDirections hr B
  apply d.dualGram C b a (B.A.toLinearMap.comp (LinearMap.inr ℝ ℝ (E 2)))
  intro x y h
  exact P.injective (Subtype.ext ((hP x).trans (h.trans (hP y).symm)))

theorem freeGram (a : d.Adapted C b) (hr : finrank ℝ d.K = 0) :
    ∃ G : E 3 ≃L[ℝ] (E 3 →L[ℝ] ℝ), ∀ (y x : E 3),
      fderiv ℝ (C.mu x) C.x ((-Complex.I) • d.v y) = G y x := by
  obtain ⟨P,hP⟩ := d.freeDirections hr
  have hi : Function.Injective d.v :=
    fun x y h => P.injective (Subtype.ext ((hP x).trans (h.trans (hP y).symm)))
  obtain ⟨G,hG⟩ := d.dualGram C b a LinearMap.id hi
  exact ⟨G,fun y x => by simpa using hG y x 0 d.W.zero_mem⟩

end Base
end Geo

#print axioms Geo.Base.actual
#print axioms Geo.Base.classified
#print axioms Geo.Base.extended
#print axioms Geo.Base.freeFrame
#print axioms Geo.Base.sideFrame
#print axioms Geo.Base.sideGram
#print axioms Geo.Base.freeGram

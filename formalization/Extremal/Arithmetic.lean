import RoundTwo.Transfer
import Geo.Results
import Geo.ForwardContact

noncomputable section
open Set MeasureTheory PolarVolumes PolarVolumes.Area RoundTwo
open PolarVolumes.Reduction.Patch (Coord)
open scoped Real IntermediateField
namespace Extremal

/-- A diagram for the supplied scalar. Existence must be proved on every competitor. -/
structure Diagram (n : ℕ) (v : ℝ) : Prop where
  many : 3 ≤ n
  realization : ∃ (s : Set Plane) (z : Plane) (q : ℚ),
    s.Finite ∧ (∀ x ∈ s, Polygon.RationalPoint x) ∧
    Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ) ∧
    z ∈ interior (convexHull ℝ s) ∧
    IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z ∧
    0 < q ∧ v = (q : ℝ) * Minimum.area (convexHull ℝ s) z

def Estimate (k : ℕ) (v : ℝ) : Prop :=
  IsAlgebraic ℚ v ∧ Module.finrank ℚ ℚ⟮v⟯ ≤ 2*k^2+k+1

theorem transfer {k n : ℕ} {v : ℝ} (h : Diagram n v) (hc : n ≤ k+3) :
    Estimate k v := by
  obtain ⟨s,z,q,hs,hq,he,hz,hm,hp,rfl⟩ := h.realization
  have hu := Bound.R8d_BOUND hs hq ⟨z,hz⟩ h.many he
  have hb := Transfer.bound (hu.2 z hz hm).2 q hp.ne'
  have hk : n-3 ≤ k := by omega
  exact ⟨hb.2.1, hb.2.2.2.2.trans (by unfold budget; gcongr)⟩

open P2Q PolarVolumes.Analytic LinkIntegral
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 50000
set_option maxRecDepth 3000

/-- All scalar values. No algebraic or finiteness test on the value. -/
def Realized (k : ℕ) (v : ℝ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M)
    (_ : ChartedSpace Coord M) (K : Type) (D : K → OpenPartialHomeomorph M Coord)
    (g : K → P2Q.Field) (ξ : K → Domain → Domain) (η : K → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M),
    Geo.Forward.Eligible k D g ξ η a b ν ∧ v = (ν univ).toReal / π^3

def degrees (k : ℕ) : Set ℕ :=
  {n | ∃ v, Realized k v ∧ Module.finrank ℚ ℚ⟮v⟯ = n}

theorem attainment (k : ℕ) :
    ∃ v, Realized k v ∧ IsAlgebraic ℚ v ∧ Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1 := by
  obtain ⟨M,tm,mm,cm,K,D,g,ξ,η,a,b,ν,h,_,_,_,_,_,ha,hd⟩ := Geo.witness k
  exact ⟨_,⟨M,tm,mm,cm,K,D,g,ξ,η,a,b,ν,h,rfl⟩,ha,hd⟩

theorem greatest {k : ℕ} (upper : ∀ v, Realized k v → Estimate k v) :
    IsGreatest (degrees k) (2*k^2+k+1) := by
  obtain ⟨v,hv,_,hd⟩ := attainment k
  refine ⟨⟨v,hv,hd⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (upper u hu).2

end Extremal
#print axioms Extremal.transfer
#print axioms Extremal.attainment
#print axioms Extremal.greatest

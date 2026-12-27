import Fwd.Degree

noncomputable section
namespace Fwd
open PolarVolumes.Reduction.Patch (Coord)
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Area Transverse
open ConeHessian Dynamics Moment Comparison Analytic.Patch
open Sharp RoundTwo.Gen Realization
open scoped ENNReal ContDiff Manifold Real Topology Classical IntermediateField
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 65000
set_option synthInstance.maxHeartbeats 900000


/-- The degree test is external to LinkMetric. No fan or fixed toric presentation. -/
def GeometricDegree (k d : ℕ) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : MeasurableSpace M)
    (_ : ChartedSpace Coord M) (K : Type) (D : K → OpenPartialHomeomorph M Coord)
    (g : K → P2Q.Field) (ξ : K → Domain → Domain) (η : K → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M),
      LinkMetric D g ξ η a b ν ∧ SimplyConnectedSpace M ∧ P2Link.betti M k ∧
      IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
      Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = d

/-- Existence on each Betti stratum. No upper bound over other links is asserted. -/
theorem attainment (k : ℕ) : GeometricDegree k (2*k^2+k+1) := by
  obtain ⟨s,z,hs,hw,S,c,hp,ν,hL,_,hb,hsc,law⟩ := realize k
  have ha := Fwd.degree hs c hp hw ν law.2.1
  let _ := Section.levelSpace (Section.potential_data (covered hs) c) hp (covered hs)
  exact ⟨Section.level c.choose,_,_,Section.levelSpace (Section.potential_data (covered hs) c)
    hp (covered hs),_,dd c (covered hs) hp,gg c (covered hs) hp,
    xx c (covered hs) hp,ee c (covered hs) hp,aa c,direction z,ν,hL,hsc,hb,ha.2⟩

theorem smallCases :
    GeometricDegree 0 1 ∧ GeometricDegree 1 4 ∧
    GeometricDegree 2 11 ∧ GeometricDegree 3 22 :=
  ⟨attainment 0,attainment 1,attainment 2,attainment 3⟩

theorem unitVolume :
    ∃ (S : Solution (interior (body (ray (0 : Param 0 ℤ)) ![1/3,1/3])))
      (c : ChartConclusion (ray (0 : Param 0 ℤ)) ![1/3,1/3] S)
      (hp : ReebSlice.positive (ray (0 : Param 0 ℤ)) (direction ![1/3,1/3]))
      (ν : Measure (Section.level c.choose)),
      intrinsicLevel Sharp.Tri.strict c hp ν ∧
      SimplyConnectedSpace ↥(Section.level c.choose) ∧ P2Link.betti ↥(Section.level c.choose) 0 ∧
      (ν univ).toReal / π^3 = 1 := by
  let _ := linkChart Sharp.Tri.strict
  let _ := coneChart Sharp.Tri.strict
  obtain ⟨_,hw,area⟩ := Sharp.attainment 3 le_rfl
  obtain ⟨S,c,hp,se,_,_,_,hsc,hb,ν,hν,he,hv,_⟩ := fullLevel Sharp.Tri.strict hw
  refine ⟨S,c,hp,ν,Realization.identify c _ hp (equivariant Sharp.Tri.strict) se ν hν
    he.1.2.2.1,hsc,hb,?_⟩
  rw [hv,area]
  norm_num

#check GeometricDegree
#print axioms GeometricDegree
#check attainment
#print axioms attainment
#check smallCases
#print axioms smallCases
#check unitVolume
#print axioms unitVolume
end Fwd

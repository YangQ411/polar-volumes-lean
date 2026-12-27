import Fwd.FanLevel

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open scoped Real IntermediateField
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000

/-- The conclusion of the measured-level construction. These assertions
are supplied by the theorem below, never imposed on an arbitrary input link. -/
def MeasuredLevel (m : ℕ) (s : Param m ℤ) (z : Plane) (hs : Strict (Sharp.point s)) :=
    letI := linkChart hs
    letI := coneChart hs
    ∃ (S : Solution (interior (body (ray s) z))) (c : ChartConclusion (ray s) z S)
      (hp : ReebSlice.positive (ray s) (direction z)),
      SasakiEinstein c (covered hs) hp (sectionT s) (σ m) ∧
      Neutral c (covered hs) hp (asFan hs) ∧
      PolarMinimum (asFan hs) z ∧ GeometricMinimum c (covered hs) hp ∧
      SimplyConnectedSpace ↥(Section.level c.choose) ∧ P2Link.betti ↥(Section.level c.choose) m ∧
      ∃ ν, RiemannianMeasure c (covered hs) hp ν ∧
        ExactVolume c (covered hs) hp (asFan hs) (2*m^2+m+1) ν ∧
        (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (Sharp.point s)) z / 27 ∧
        ℚ⟮(ν univ).toReal / π^3⟯ = ℚ⟮RoundTwo.Minimum.area (hull (Sharp.point s)) z⟯ ∧
        IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
        Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*m^2+m+1

theorem uniformLevel (m : ℕ) :
    ∃ (s : Param m ℤ) (z : Plane) (hs : Strict (Sharp.point s)),
      Sharp.Witness (m+3) (hull (Sharp.point s)) z ∧
      Admissible (Sharp.point s) ∧ UnitCorner (Sharp.point s) ∧
      Sharp.point s (iC m) = (0,1) ∧ Sharp.point s (iO m) = (0,0) ∧
      Sharp.point s (iX m) = (1,0) ∧ MeasuredLevel m s z hs := by
  obtain ⟨s,z,hs,hw,ha,hu,hc,ho,hx⟩ := selected m
  exact ⟨s,z,hs,hw,ha,hu,hc,ho,hx,fullLevel hs hw⟩

/-- The anchored triangle has the numerical normalization at the constructed level.
No use of this normalization to infer an isometry. -/
theorem triangleMass :
    let s : Param 0 ℤ := 0
    let z : Plane := ![1/3,1/3]
    letI := linkChart Tri.strict
    letI := coneChart Tri.strict
    ∃ (S : Solution (interior (body (ray s) z))) (c : ChartConclusion (ray s) z S)
      (hp : ReebSlice.positive (ray s) (direction z)),
      SasakiEinstein c (covered Tri.strict) hp (sectionT s) (σ 0) ∧
      SimplyConnectedSpace ↥(Section.level c.choose) ∧ P2Link.betti ↥(Section.level c.choose) 0 ∧
      ∃ ν, RiemannianMeasure c (covered Tri.strict) hp ν ∧
        (ν univ).toReal / π^3 = 1 ∧ IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
        Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 1 := by
  let _ := linkChart Tri.strict
  let _ := coneChart Tri.strict
  obtain ⟨S,c,hp,se,_,_,_,sc,hb,ν,hν,_,eq,_,al,d⟩ :=
    fullLevel Tri.strict (Sharp.attainment 3 le_rfl).2.1
  rw [(Sharp.attainment 3 le_rfl).2.2] at eq
  exact ⟨S,c,hp,se,sc,hb,ν,hν,eq.trans (by norm_num),al,d⟩

#check Fwd.Y
#print axioms Fwd.Y
#check Fwd.Proper
#print axioms Fwd.Proper
#check MeasuredLevel
#print axioms MeasuredLevel
#check uniformLevel
#print axioms uniformLevel
#check triangleMass
#print axioms triangleMass
end Fwd


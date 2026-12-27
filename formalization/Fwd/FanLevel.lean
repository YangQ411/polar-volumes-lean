import Fwd.Connectivity
import Fwd.Betti

/-! Simultaneous realization on the same chosen smooth measured level. -/
noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open scoped Real IntermediateField
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000
variable {m : ℕ} {s : Param m ℤ} {z : Plane}

theorem strictMinimum (hs : Strict (Sharp.point s))
    (hw : Sharp.Witness (m+3) (hull (Sharp.point s)) z) : PolarMinimum (asFan hs) z := by
  have hz := hw.2.2.1
  refine ⟨hz.1,fun y hy => ⟨hz.2 hy,?_,?_⟩⟩
  · intro eq
    have eq' : RoundTwo.Minimum.area (hull (Sharp.point s)) z =
        RoundTwo.Minimum.area (hull (Sharp.point s)) y := eq
    apply hw.2.1.unique _ hz
    refine ⟨hy,?_⟩
    intro w h
    exact eq'.symm.le.trans (hz.2 h)
  · rintro rfl
    rfl

/-- Includes the original unit triangle at m=0 if the explicit standard choice is supplied. -/
theorem fullLevel (hs : Strict (Sharp.point s))
    (hw : Sharp.Witness (m+3) (hull (Sharp.point s)) z) :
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
        Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*m^2+m+1 := by
  let _ := linkChart hs
  let _ := coneChart hs
  obtain ⟨S,c,hp,hn⟩ := measured hs hw
  obtain ⟨ν,hν,_⟩ := neutral_unique c (covered hs) hp (asFan hs) hn
  have hc := riemannian_isLevelVolume c (covered hs) hp hν
  have eq : (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (Sharp.point s)) z / 27 :=
    (hn.2.2.2 ν hc).2.2.2
  have scalar : (ν univ).toReal / π^3 =
      algebraMap ℚ ℝ (2/27) * RoundTwo.Minimum.area (hull (Sharp.point s)) z := by
    rw [eq]; norm_num; ring
  have H := RoundTwo.Transfer.rescale (RoundTwo.Minimum.area (hull (Sharp.point s)) z)
    (2/27) (by norm_num)
  rw [← scalar] at H
  have alg := H.2.2.mp hw.2.2.2.1
  have deg : Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*m^2+m+1 :=
    H.2.1.symm.trans (hw.2.2.2.2.trans (by simp [RoundTwo.budget]))
  have hi : IsIntegral ℚ (2 * (asFan hs).polarArea z / 27) := by
    rw [eq] at alg
    exact alg.isIntegral
  have hd : Module.finrank ℚ ℚ⟮2 * (asFan hs).polarArea z / 27⟯ = 2*m^2+m+1 := by
    rw [eq] at deg
    exact deg
  have hm := strictMinimum hs hw
  have ht := contact_torus c (covered hs) hp (equivariant hs)
  exact ⟨S,c,hp,neutral_cone c (covered hs) hp (asFan hs) (sectionT s) hn
    (smoothCone hs) (equivariant hs) (σ m) (labels hs) (smoothBridge hs), hn,hm,
    neutral_minimum c (covered hs) hp (asFan hs) (dualEq hs) hm hn hi hd ht,
    (simplyConnected hs c).2,(betti hs c).2,ν,hν,
    neutral_volume c (covered hs) hp (asFan hs) (dualEq hs) hm.1 hn hi hd ν hν,
    eq,H.1.symm,alg,deg⟩

#check strictMinimum
#print axioms strictMinimum
#check fullLevel
#print axioms fullLevel
end Fwd

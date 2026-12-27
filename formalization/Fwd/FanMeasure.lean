import Fwd.FanCone
import Results.PlusNeutral
import RoundTwo.Transfer

/-! Uniform measured levels with the actual Phase I sharp volumes. -/
noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open scoped Real IntermediateField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000
variable {m : ℕ} {s : Param m ℤ} {z : Plane}

/-- The terminal solution uses the unique minimizer of the same polygon. -/
theorem measured (hs : Strict (point s)) (hw : Sharp.Witness (m+3) (hull (point s)) z) :
    ∃ (S : Solution (interior (body (ray s) z))) (c : ChartConclusion (ray s) z S)
      (hp : ReebSlice.positive (ray s) (direction z)), Neutral c (covered hs) hp (asFan hs) := by
  have ht : ∀ i, (ray s i).2.2 = 1 := fun _ => rfl
  have hz : z ∈ interior (asFan hs).body := hw.2.2.1.1
  have hm : IsMinOn (asFan hs).polarArea (interior (asFan hs).body) z := hw.2.2.1.2
  obtain ⟨d⟩ := Plus.terminal ht (dualEq hs) (good hs) hz hm
  have hp := (ReebSlice.positive_iff _ _ (dualEq hs) z).mpr hz
  let c := from_compact (dualEq hs) ht (covered hs) hz d
  exact ⟨_, c, hp, neutral c (covered hs) hp (patch hs (iC m)) _ (dualEq hs) hz (latticeFG s)⟩

/-- The comparison is on the actual level measure from the neutral construction. -/
theorem measuredSharp (m : ℕ) :
    ∃ (s : Param m ℤ) (z : Plane) (hs : Strict (point s)),
      Sharp.Witness (m+3) (hull (point s)) z ∧
      ∃ (S : Solution (interior (body (ray s) z))) (c : ChartConclusion (ray s) z S)
        (hp : ReebSlice.positive (ray s) (direction z)),
        Neutral c (covered hs) hp (asFan hs) ∧
        ∃ ν, RiemannianMeasure c (covered hs) hp ν ∧
          (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (point s)) z / 27 ∧
          ℚ⟮(ν univ).toReal / π^3⟯ = ℚ⟮RoundTwo.Minimum.area (hull (point s)) z⟯ ∧
          IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
          Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*m^2+m+1 := by
  obtain ⟨s,z,hs,hw⟩ := select m
  obtain ⟨S,c,hp,hn⟩ := measured hs hw
  obtain ⟨ν,hν,_⟩ := neutral_unique c (covered hs) hp (asFan hs) hn
  have hc := riemannian_isLevelVolume c (covered hs) hp hν
  have eq : (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (point s)) z / 27 :=
    (hn.2.2.2 ν hc).2.2.2
  refine ⟨s,z,hs,hw,S,c,hp,hn,ν,hν,eq,?_⟩
  have hc' := RoundTwo.Transfer.rescale (RoundTwo.Minimum.area (hull (point s)) z)
    (2/27) (by norm_num)
  rw [eq, show 2 * RoundTwo.Minimum.area (hull (point s)) z / 27 =
    algebraMap ℚ ℝ (2/27) * RoundTwo.Minimum.area (hull (point s)) z by norm_num; ring]
  refine ⟨hc'.1.symm,hc'.2.2.mp hw.2.2.2.1,hc'.2.1.symm.trans (hw.2.2.2.2.trans ?_)⟩
  simp [RoundTwo.budget]

#check measured
#print axioms measured
#check measuredSharp
#print axioms measuredSharp
end Fwd


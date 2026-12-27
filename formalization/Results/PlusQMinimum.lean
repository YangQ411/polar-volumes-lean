import Results.PlusQExact
import Results.FanBoundary

noncomputable section
namespace PolarVolumes.Plus.Quadratic

theorem polarMinimum :
    center ∈ interior fan.body ∧
    2*fan.polarArea center/27 = (46+13*Real.sqrt 13)/324 ∧
    (∀ w ∈ interior fan.body, fan.polarArea center ≤ fan.polarArea w ∧
      (fan.polarArea center = fan.polarArea w ↔ w = center)) ∧
    ∀ w ∈ frontier fan.body, Filter.Tendsto fan.polarArea
      (nhdsWithin w (interior fan.body)) Filter.atTop := by
  have hz : center ∈ interior fan.body := (inside _).mpr feasible
  refine ⟨hz, ?_, ?_, fan.boundary⟩
  · rw [formula _ hz]
    exact area_value
  intro w hw
  obtain ⟨hl,he⟩ := optimal _ _ ((inside _).mp hw)
  rw [formula _ hz, formula _ hw]
  refine ⟨hl, fun eq => ?_, fun eq => by rw [eq]⟩
  exact Area.plane_ext (he eq).1 (he eq).2

#print axioms polarMinimum
end PolarVolumes.Plus.Quadratic

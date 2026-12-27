import Results.RealizeJet

noncomputable section
namespace PolarVolumes.LocalLift
open Lifted

abbrev ChartJet := ℝ × Grad Z4 × Hess Z4

def chartEntries (u : Z4 → ℝ) (x : Z4) : ChartJet :=
  (u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

#print axioms chartEntries
end PolarVolumes.LocalLift

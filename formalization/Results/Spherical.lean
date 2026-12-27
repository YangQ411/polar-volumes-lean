import Results.Comparison
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace PolarVolumes.Spherical
open MeasureTheory Set Area Truncation Comparison
open scoped Real ENNReal

abbrev E := EuclideanSpace ℝ (Fin 6)

theorem sphere_measure : (volume : Measure E).toSphere.real univ = π^3 := by
  rw [Measure.toSphere_real_apply_univ,measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp [E])]
  simp [E,Nat.factorial,ENNReal.toReal_ofReal (show 0 ≤ π^3/6 by positivity)]
  ring

local instance : Fact (0 < 2*π) := ⟨by positivity⟩
abbrev Angle := Fin 3 → AddCircle (2*π)
theorem angle_measure : (volume : Measure Angle).real univ = (2*π)^3 := by
  have e := volume_pi_pi (fun _ : Fin 3 => (univ : Set (AddCircle (2*π))))
  simp [AddCircle.measure_univ] at e
  simp [measureReal_def,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.pi_pos.le]

def angularCut {ι : Type} (F : Fan ι) (z : Plane) :=
  (metricCut F z) ×ˢ (univ : Set Angle)

theorem angular_measure {ι : Type} (F : Fan ι) (z : Plane) :
    volume.real (angularCut F z) =
      (2*π)^3 * (volume (metricCut F z)).toReal := by
  unfold angularCut
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,mul_comm]
  rw [← angle_measure]
  rfl

theorem relative {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι) (z : Plane)
    (hz : z ∈ interior F.body) :
    6 * volume.real (angularCut F z) / (volume : Measure E).toSphere.real univ =
      2 * F.polarArea z / 27 := by
  rw [angular_measure,sphere_measure,← mul_assoc,metric_factor F z hz]

end PolarVolumes.Spherical

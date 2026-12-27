import RoundTwo.Sharpness
import RoundTwo.WGeometry
import RoundTwo.WChange
import RoundTwo.WIrred

/-! # The unrestricted four-vertex maximum, attained by W -/
noncomputable section
namespace RoundTwo.Quadrilateral
open WGeometry PolarVolumes.Area IntermediateField

theorem quartic (z : Plane) (hz : z ∈ interior fan.body)
    (hm : IsMinOn fan.polarArea (interior fan.body) z) : WElim.relation (fan.polarArea z) := by
  obtain ⟨ha,hb,hc,hd,hN,hv,hx,hy⟩ := equations z hz hm
  exact WElim.affine (z 0) (z 1) (fan.polarArea z) ha.ne' hb.ne' hc.ne' hd.ne' hN.ne' hv hx hy

theorem R9a_QUAD :
    IsGreatest (Sharpness.degrees 4) 4 ∧
    Sharpness.Integral fan ∧ fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧
    Nonempty (Fin 4 ≃ fan.body.extremePoints ℝ) ∧
    ∃ z ∈ interior fan.body, IsMinOn fan.polarArea (interior fan.body) z ∧
      0 < fan.polarArea z ∧ WElim.relation (fan.polarArea z) ∧
      IsIntegral ℚ (fan.polarArea z) ∧ Module.finrank ℚ ℚ⟮fan.polarArea z⟯ = 4 := by
  obtain ⟨z,⟨hz,hm⟩,_⟩ := fan.uniqueMinimum WGeometry.nonempty
  have hp := quartic z hz hm
  obtain ⟨ha,hdeg⟩ := WIrred.root_degree (fan.polarArea z) hp
  exact ⟨Sharpness.maximum fan (by decide) integral z hz hm hdeg (by decide),
    integral,rfl,fan.extreme,Sharpness.extremes fan (by decide),
    z,hz,hm,Minimum.positive fan z hz,hp,ha,hdeg⟩

end RoundTwo.Quadrilateral

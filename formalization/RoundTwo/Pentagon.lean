import RoundTwo.Sharpness
import Results.PentagonGeometry

/-! The explicit integral pentagon attains the five-vertex upper bound. -/
noncomputable section
namespace RoundTwo.Pentagon
open PolarVolumes.Area PolarVolumes.PentagonGeometry PolarVolumes.PentagonExact IntermediateField

theorem lattice : Sharpness.Integral fan := by
  intro i j
  change ∃ a : ℤ, (a : ℝ) = vertex i j
  rw [polygonData.2.2.2.2.1 i]
  fin_cases j
  · exact ⟨(PolarVolumes.PentagonToric.ray i).1,rfl⟩
  · exact ⟨(PolarVolumes.PentagonToric.ray i).2.1,rfl⟩

/-- Identify the degree-eleven minimizer with the isolated point by the
strict equality criterion in the inherited minimum theorem. -/
theorem R9a_PENT :
    IsGreatest (Sharpness.degrees 5) 11 ∧
    Sharpness.Integral fan ∧
    fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧
    Nonempty (Fin 5 ≃ fan.body.extremePoints ℝ) ∧
    (∀ i j, fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i) ∧
    ∃ z ∈ interior fan.body,
      IsMinOn fan.polarArea (interior fan.body) z ∧
      z 0 ∈ isolator ∧ elim (z 0) = 0 ∧ z 1 = numA (z 0) / numB (z 0) ∧
      Minimum.area (convexHull ℝ (Set.range vertex)) z = fan.polarArea z ∧
      fan.polarArea z = numC (z 0) / numD (z 0) ∧
      0 < fan.polarArea z ∧ IsIntegral ℚ (fan.polarArea z) ∧
      Module.finrank ℚ ℚ⟮fan.polarArea z⟯ = 11 := by
  obtain ⟨z,hz,hm,_,hi,hd⟩ := minimumDegree
  obtain ⟨w,hw,hx,he,hy,hv,hwmin⟩ := polarMinimum.1
  have hzw : z = w := (hwmin z hz).2.mp (le_antisymm (hwmin z hz).1 (hm hw))
  subst w
  exact ⟨Sharpness.maximum fan (by decide) lattice z hz hm hd rfl,
    lattice,polygonData.1,polygonData.2.1,Sharpness.extremes fan (by decide),
    polygonData.2.2.2.2.2.2.1,z,hz,hm,hx,he,hy,Sharpness.observed fan z,hv,
    Minimum.positive fan z hz,hi,hd⟩

end RoundTwo.Pentagon

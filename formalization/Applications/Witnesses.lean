import RoundTwo.Triangle
import RoundTwo.Quadrilateral
import RoundTwo.Pentagon
import RoundTwo.Transfer

/-! Actual polygon minima, including the witness-specific arithmetic information. -/
noncomputable section
namespace ConsumerX
open RoundTwo PolarVolumes.Area IntermediateField

set_option maxHeartbeats 1500000

def Exact (v : ℝ) (d : ℕ) :=
  0 < v ∧ ℚ⟮v⟯ = ℚ⟮2*v/27⟯ ∧
    Module.finrank ℚ ℚ⟮2*v⟯ = d ∧ Module.finrank ℚ ℚ⟮2*v/27⟯ = d ∧
    (minpoly ℚ (2*v/27)).natDegree = d

theorem attained {n d : ℕ} (hn : 3 ≤ n) (F : Fan (Fin n))
    (hi : Sharpness.Integral F) (he : Nonempty (Fin n ≃ F.body.extremePoints ℝ))
    (z : Plane) (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z)
    (hd : Module.finrank ℚ ℚ⟮F.polarArea z⟯ = d) :
    Exact (F.polarArea z) d := by
  have hq : ∀ x ∈ Set.range F.p, Polygon.RationalPoint x := by
    rintro x ⟨i,rfl⟩ j
    obtain ⟨a,ha⟩ := hi i j
    exact ⟨(a : ℚ),by simpa using ha⟩
  have h : 0 < F.polarArea z ∧ Transfer.Normalized n (F.polarArea z) :=
    (Transfer.R9b_SCALE (Set.finite_range _) hq ⟨z,hz⟩ hn he).2 z hz hm
  obtain ⟨hp,h₁,h₂,hr,ht,_,_,hb⟩ := h
  have hu := ht.symm.trans (hr.symm.trans hd)
  exact ⟨hp,h₁.trans h₂,hr.symm.trans hd,hu,
    (IntermediateField.adjoin.finrank hb.2.1.isIntegral).symm.trans hu⟩

theorem standard :
    let v := Triangle.fan.polarArea Triangle.center
    IsMinOn Triangle.fan.polarArea (interior Triangle.fan.body) Triangle.center ∧
      Exact v 1 ∧ 2*v/27 = 1 := by
  obtain ⟨_,hi,_,_,he,hz,hm,_,hv,_,_,hd⟩ := Triangle.R9a_TRI
  refine ⟨hm,attained (by decide) Triangle.fan hi he _ hz hm hd,?_⟩
  norm_num [hv]

theorem four_vertices :
    let F := WGeometry.fan
    F.body.extremePoints ℝ = Set.range (![![0,0], ![1,0], ![3,1], ![1,2]] : Fin 4 → Plane) ∧
    ∃ z ∈ interior F.body, IsMinOn F.polarArea (interior F.body) z ∧
      let v := Minimum.area F.body z
      Exact v 4 ∧
      1024000*v^4 + 8294400*v^3 - 16956000*v^2 - 24485652*v - 1594323 = 0 := by
  obtain ⟨_,hi,_,hex,he,z,hz,hm,_,hp,_,hd⟩ := Quadrilateral.R9a_QUAD
  exact ⟨hex,z,hz,hm,attained (by decide) WGeometry.fan hi he z hz hm hd,hp⟩

open PolarVolumes.PentagonGeometry PolarVolumes.PentagonExact in
theorem five_vertices :
    ∃ z ∈ interior fan.body, IsMinOn fan.polarArea (interior fan.body) z ∧
      z 0 ∈ isolator ∧ elim (z 0) = 0 ∧ z 1 = numA (z 0) / numB (z 0) ∧
      Minimum.area fan.body z = numC (z 0) / numD (z 0) ∧
      Exact (numC (z 0) / numD (z 0)) 11 := by
  obtain ⟨_,hi,_,_,he,_,z,hz,hm,hx,ha,hy,_,hv,_,_,hd⟩ := Pentagon.R9a_PENT
  refine ⟨z,hz,hm,hx,ha,hy,hv,?_⟩
  rw [← hv]
  exact attained (by decide) fan hi he z hz hm hd

#print axioms attained
#print axioms standard
#print axioms four_vertices
#print axioms five_vertices
end ConsumerX

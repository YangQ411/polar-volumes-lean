import RoundTwo.Sharpness

/-! The standard lattice triangle and its exact ordinary polar minimum. -/
noncomputable section
namespace RoundTwo.Triangle
open PolarVolumes.Area IntermediateField

def vertex : Fin 3 → Plane := ![![0,0], ![1,0], ![0,1]]
def outward : Fin 3 → Plane := ![![0,-1], ![1,1], ![-1,0]]
def center : Plane := ![1/3,1/3]

set_option maxHeartbeats 1000000 in
def fan : Fan (Fin 3) where
  p := vertex
  u := outward
  prev := ![2,0,1]
  next := ![1,2,0]
  inj := by
    intro i j h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num [vertex] at h₀ <;> norm_num [vertex] at h₁
  rot := by
    intro i y
    fin_cases i <;> norm_num [wedge,dot,vertex,outward]
  ends := by decide
  face := by
    intro i
    fin_cases i <;> norm_num [dot,vertex,outward]
  support := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dot,vertex,outward]
  pos := by
    intro i
    fin_cases i <;> norm_num [wedge,outward]

theorem lattice : Sharpness.Integral fan := by
  intro i j
  let a : Fin 3 → Fin 2 → ℤ := ![![0,0], ![1,0], ![0,1]]
  refine ⟨a i j,?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [a,fan,vertex]

theorem inside : center ∈ interior fan.body := by
  rw [fan.interior_iff]
  intro i
  fin_cases i <;> norm_num [Fan.slack,fan,vertex,outward,center,dot]

theorem exact_area : fan.polarArea center = 27/2 := by
  rw [fan.area_formula center inside]
  norm_num [Fin.sum_univ_succ,Fan.slack,fan,vertex,outward,center,dot,wedge]

theorem minimizes : IsMinOn fan.polarArea (interior fan.body) center := by
  have hs : ∀ v, ∑ i, fan.correction center v i = 0 := by
    intro v
    norm_num [Fin.sum_univ_succ,Fan.correction,PolarVolumes.PentagonExact.correction,
      Fan.num,Fan.slope,Fan.slack,fan,vertex,outward,center,dot,wedge]
    ring
  intro w hw
  by_cases he : w = center
  · exact le_of_eq (congrArg fan.polarArea he.symm)
  · exact (fan.strictMinimum center inside hs w hw he).le

theorem R9a_TRI :
    IsGreatest (Sharpness.degrees 3) 1 ∧
    Sharpness.Integral fan ∧
    fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧
    Nonempty (Fin 3 ≃ fan.body.extremePoints ℝ) ∧
    center ∈ interior fan.body ∧
    IsMinOn fan.polarArea (interior fan.body) center ∧
    Minimum.area (convexHull ℝ (Set.range vertex)) center = fan.polarArea center ∧
    fan.polarArea center = 27/2 ∧ 0 < fan.polarArea center ∧
    IsAlgebraic ℚ (fan.polarArea center) ∧ Module.finrank ℚ ℚ⟮fan.polarArea center⟯ = 1 := by
  have he := Sharpness.extremes fan (by decide)
  have h : 0 < fan.polarArea center ∧ Bound.Conclusion 3 (fan.polarArea center) :=
    (Bound.lattice (Set.finite_range _) (Sharpness.integral_range fan lattice)
      ⟨center,inside⟩ (by decide) he).2 center inside minimizes
  obtain ⟨hp,_,ha,_,hfin,hu⟩ := h
  have hd : Module.finrank ℚ ℚ⟮fan.polarArea center⟯ = 1 :=
    Nat.le_antisymm hu (Module.finrank_pos)
  exact ⟨Sharpness.maximum fan (by decide) lattice center inside minimizes hd rfl,
    lattice,rfl,fan.extreme,he,inside,minimizes,Sharpness.observed fan center,exact_area,hp,ha,hd⟩

end RoundTwo.Triangle

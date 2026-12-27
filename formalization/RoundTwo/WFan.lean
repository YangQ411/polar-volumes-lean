import Results.FanMinimum

/-! # The registered lattice quadrilateral W -/

noncomputable section
namespace RoundTwo.WGeometry
open PolarVolumes.Area

def vertex : Fin 4 → Plane := ![![0,0], ![1,0], ![3,1], ![1,2]]
def outward : Fin 4 → Plane := ![![0,-1], ![1,-2], ![1,2], ![-2,1]]
def predIndex : Fin 4 → Fin 4 := ![3,0,1,2]
def succIndex : Fin 4 → Fin 4 := ![1,2,3,0]

set_option maxHeartbeats 1400000 in
def fan : Fan (Fin 4) where
  p := vertex
  u := outward
  prev := predIndex
  next := succIndex
  inj := by
    intro i j h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num [vertex] at h₀ <;> norm_num [vertex] at h₁
  rot := by
    intro i y
    fin_cases i <;> norm_num [wedge,dot,vertex,outward,succIndex] <;> ring
  ends := by decide
  face := by
    intro i
    fin_cases i <;> norm_num [dot,vertex,outward,succIndex]
  support := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dot,vertex,outward]
  pos := by
    intro i
    fin_cases i <;> norm_num [wedge,outward,predIndex]

def slacks (x y : ℝ) : Fin 4 → ℝ := ![y,1-x+2*y,5-x-2*y,2*x-y]

theorem slack_eq (z : Plane) (i : Fin 4) :
    fan.slack i z = slacks (z 0) (z 1) i := by
  fin_cases i <;> norm_num [Fan.slack,fan,dot,vertex,outward,slacks] <;> ring

theorem det_eq (i : Fin 4) :
    wedge (fan.u (fan.prev i)) (fan.u i) = ![2,1,4,5] i := by
  fin_cases i <;> norm_num [fan,outward,wedge,predIndex]

theorem inside (z : Plane) :
    z ∈ interior fan.body ↔ 0 < z 1 ∧ 0 < 1 - z 0 + 2*z 1 ∧
      0 < 5 - z 0 - 2*z 1 ∧ 0 < 2*z 0 - z 1 := by
  rw [fan.interior_iff]
  simp_rw [slack_eq]
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem strict_rows (i j : Fin 4) :
    fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i := by
  rw [slack_eq]
  fin_cases i <;> fin_cases j <;> norm_num [slacks,vertex,succIndex]

theorem reference : ![1,1] ∈ interior fan.body := by
  rw [inside]
  norm_num

theorem nonempty : (interior fan.body).Nonempty := ⟨_,reference⟩

theorem integral (i : Fin 4) (j : Fin 2) : ∃ a : ℤ, (a : ℝ) = vertex i j := by
  refine ⟨(![![0,0], ![1,0], ![3,1], ![1,2]] : Fin 4 → Fin 2 → ℤ) i j,?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [vertex]

theorem polygonData : fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧ Function.Injective vertex ∧
    (interior fan.body).Nonempty ∧ (∀ i j, ∃ a : ℤ, (a : ℝ) = vertex i j) ∧
    (∀ i j, fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i) :=
  ⟨rfl,fan.extreme,fan.inj,nonempty,integral,strict_rows⟩

set_option maxHeartbeats 900000 in
theorem formula (z : Plane) (hz : z ∈ interior fan.body) :
    fan.polarArea z * z 1 * (1-z 0+2*z 1) * (5-z 0-2*z 1) * (2*z 0-z 1) =
      5-z 0+8*z 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := (inside z).mp hz
  rw [fan.area_formula z hz]
  simp_rw [slack_eq,det_eq]
  norm_num [Fin.sum_univ_succ, slacks, show fan.prev = predIndex from rfl, predIndex]
  field_simp
  ring

end RoundTwo.WGeometry

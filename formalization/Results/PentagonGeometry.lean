import Results.FanExtreme
import Results.FanBoundary
import Results.PolarArea
import Results.PentagonFields
import Results.PentagonToric

/-! The exact integer pentagon and its cyclic fan. -/
noncomputable section
namespace PolarVolumes.PentagonGeometry
open PolarVolumes.Area

def vertex : Fin 5 → Plane :=
  ![![0,0], ![1,0], ![3,1], ![2,4], ![0,1]]

def outward : Fin 5 → Plane :=
  ![![0,-1], ![1,-2], ![3,1], ![-3,2], ![-1,0]]

def predIndex : Fin 5 → Fin 5 := ![4,0,1,2,3]
def succIndex : Fin 5 → Fin 5 := ![1,2,3,4,0]

set_option maxHeartbeats 1400000 in
def fan : Fan (Fin 5) where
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

open PolarVolumes.PentagonExact IntermediateField

def slacks (x y : ℝ) : Fin 5 → ℝ := ![y,1-x+2*y,10-3*x-y,2+3*x-2*y,x]

theorem slack_eq (z : Plane) (i : Fin 5) :
    fan.slack i z = slacks (z 0) (z 1) i := by
  fin_cases i <;> norm_num [Fan.slack,fan,dot,vertex,outward,slacks] <;> ring

theorem det_eq (i : Fin 5) :
    wedge (fan.u (fan.prev i)) (fan.u i) = ![1,1,7,9,2] i := by
  fin_cases i <;> norm_num [fan,outward,wedge,predIndex]

theorem inside (z : Plane) :
    z ∈ interior fan.body ↔ slacksPositive (z 0) (z 1) := by
  rw [fan.interior_iff]
  simp_rw [slack_eq]
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

theorem formula (z : Plane) (hz : z ∈ interior fan.body) :
    fan.polarArea z = rationalArea (z 0) (z 1) := by
  rw [fan.area_formula z hz]
  simp_rw [slack_eq, det_eq]
  norm_num [Fin.sum_univ_succ, slacks, rationalArea, sumArea, show fan.prev = predIndex from rfl,
    predIndex]
  ring

theorem strict_rows (i j : Fin 5) :
    fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i := by
  rw [slack_eq]
  fin_cases i <;> fin_cases j <;> norm_num [slacks,vertex,succIndex]

theorem nonempty : (interior fan.body).Nonempty := by
  refine ⟨![1,1],(inside _).mpr ?_⟩
  norm_num [slacksPositive]

theorem integer_coordinates (i : Fin 5) :
    vertex i = ![((PentagonToric.ray i).1 : ℝ), ((PentagonToric.ray i).2.1 : ℝ)] := by
  fin_cases i <;> norm_num [vertex,PentagonToric.ray]

theorem primitive_edges (i : Fin 5) :
    let p := PentagonToric.ray i
    let q := PentagonToric.ray (succIndex i)
    Int.gcd (q.1-p.1) (q.2.1-p.2.1) = 1 := by
  fin_cases i <;> decide

theorem attained :
    ∃ z : Plane, z ∈ interior fan.body ∧ z 0 ∈ isolator ∧ elim (z 0) = 0 ∧
      z 1 = numA (z 0) / numB (z 0) ∧
      fan.polarArea z = numC (z 0) / numD (z 0) ∧
      (∀ w ∈ interior fan.body, fan.polarArea z ≤ fan.polarArea w ∧
        (fan.polarArea z = fan.polarArea w ↔ w = z)) ∧
      (∀ a b c : ℚ, (a : ℝ) + b*z 0 + c*z 1 = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      adjoin ℚ ({z 0,z 1} : Set ℝ) = ℚ⟮fan.polarArea z⟯ ∧
      IsIntegral ℚ (fan.polarArea z) ∧ Module.finrank ℚ ℚ⟮fan.polarArea z⟯ = 11 := by
  obtain ⟨x,y,V,hx,he,hy,hV,hp,hv,hm,hr,hf,hI,hd⟩ := PentagonFields.rational_minimum_degree
  let z : Plane := ![x,y]
  have hz : z ∈ interior fan.body := (inside z).mpr hp
  have E : fan.polarArea z = V := (formula z hz).trans hv
  refine ⟨z,hz,hx,he,hy,E.trans hV,?_,hr,?_,?_,?_⟩
  · intro w hw
    obtain ⟨le,eq⟩ := hm _ _ ((inside w).mp hw)
    refine ⟨by rw [E,formula w hw]; exact le,fun h => ?_,fun h => by rw [h]⟩
    rw [E,formula w hw] at h
    exact plane_ext (eq h).1 (eq h).2
  · rw [E]; exact hf
  · rw [E]; exact hI
  · rw [E]; exact hd

theorem minimumDegree :
    ∃ z ∈ interior fan.body, IsMinOn fan.polarArea (interior fan.body) z ∧
      adjoin ℚ ({z 0,z 1} : Set ℝ) = ℚ⟮fan.polarArea z⟯ ∧
      IsIntegral ℚ (fan.polarArea z) ∧ Module.finrank ℚ ℚ⟮fan.polarArea z⟯ = 11 := by
  obtain ⟨z,hz,_,_,_,_,hm,_,hr⟩ := attained
  exact ⟨z,hz,fun w hw => (hm w hw).1,hr⟩


theorem polygonData :
    fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧ Function.Injective vertex ∧
    (interior fan.body).Nonempty ∧
    (∀ i, vertex i = ![((PentagonToric.ray i).1 : ℝ), ((PentagonToric.ray i).2.1 : ℝ)]) ∧
    (∀ i, let p := PentagonToric.ray i
          let q := PentagonToric.ray (succIndex i)
          Int.gcd (q.1-p.1) (q.2.1-p.2.1) = 1) ∧
    (∀ i j, fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i) ∧
    (∀ i j, j ≠ i → j ≠ succIndex i → 0 < fan.slack i (vertex j)) ∧
    (∀ z, z ∈ interior fan.body ↔ slacksPositive (z 0) (z 1)) ∧
    (∀ z ∈ interior fan.body, fan.polarArea z = rationalArea (z 0) (z 1)) := by
  refine ⟨rfl, fan.extreme, fan.inj, nonempty, integer_coordinates, primitive_edges,
    strict_rows, ?_, inside, formula⟩
  intro i j a b
  exact lt_of_le_of_ne (sub_nonneg.mpr (fan.support i j))
    (Ne.symm fun h => ((strict_rows i j).mp h).elim a b)

theorem polarMinimum :
    (∃ z : Plane, z ∈ interior fan.body ∧ z 0 ∈ isolator ∧ elim (z 0) = 0 ∧
      z 1 = numA (z 0) / numB (z 0) ∧ fan.polarArea z = numC (z 0) / numD (z 0) ∧
      ∀ w ∈ interior fan.body, fan.polarArea z ≤ fan.polarArea w ∧
        (fan.polarArea z = fan.polarArea w ↔ w = z)) ∧
    (∀ w ∈ frontier fan.body, Filter.Tendsto fan.polarArea
      (nhdsWithin w (interior fan.body)) Filter.atTop) := by
  obtain ⟨z,hz,hx,he,hy,hv,hm,_⟩ := attained
  exact ⟨⟨z,hz,hx,he,hy,hv,hm⟩, fan.boundary⟩

end PolarVolumes.PentagonGeometry

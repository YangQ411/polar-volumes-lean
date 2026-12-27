import Results.GoodCone
noncomputable section
namespace PolarVolumes.Plus.Octic
open PolarVolumes.Area PolarVolumes.GoodCone
open PolarVolumes.PentagonToric (Vec det)
set_option maxHeartbeats 6000000
def ray : Fin 5 → Vec := ![(-1, -2, 1), (0, -1, 1), (1, 3, 1), (0, 2, 1), (-1, -1, 1)]
def completion : Fin 5 → Vec := ![(-4, -3, 0), (-1, -3, 0), (-3, -4, 0), (-1, -4, 0), (1, -4, 0)]
def vertex : Fin 5 → Plane := ![![-1,-2], ![0,-1], ![1,3], ![0,2], ![-1,-1]]
def outward : Fin 5 → Plane := ![![1,-1], ![4,-1], ![-1,1], ![-3,1], ![-1,0]]
def predIndex : Fin 5 → Fin 5 := ![4, 0, 1, 2, 3]
def succIndex : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]
def nextIndex := succIndex
theorem height_one : ∀ i, (ray i).2.2 = 1 := by decide
theorem adjacent_basis_det : ∀ i, det (ray i) (ray (nextIndex i)) (completion i) = 1 := by decide
theorem full_basis_det : det (ray 0) (ray 1) (ray 4) = 1 := by decide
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


def slacks (x y : ℝ) : Fin 5 → ℝ := ![1-x+y,1-4*x+y,2+x-y,2+3*x-y,1+x]
def slacksPositive (x y : ℝ) := ∀ i, 0 < slacks x y i
def rationalArea (x y : ℝ) := (1/(slacks x y 4 * slacks x y 0) + 3/(slacks x y 0 * slacks x y 1) + 3/(slacks x y 1 * slacks x y 2) + 2/(slacks x y 2 * slacks x y 3) + 1/(slacks x y 3 * slacks x y 4))/2
theorem slack_eq (z : Plane) (i : Fin 5) :
    fan.slack i z = slacks (z 0) (z 1) i := by
  fin_cases i <;> norm_num [Fan.slack,fan,dot,vertex,outward,slacks] <;> ring

theorem det_eq (i : Fin 5) :
    wedge (fan.u (fan.prev i)) (fan.u i) = ![1, 3, 3, 2, 1] i := by
  fin_cases i <;> norm_num [fan,outward,wedge,predIndex]

theorem inside (z : Plane) :
    z ∈ interior fan.body ↔ slacksPositive (z 0) (z 1) := by
  rw [fan.interior_iff]
  simp_rw [slack_eq]
  rfl
theorem formula (z : Plane) (hz : z ∈ interior fan.body) :
    fan.polarArea z = rationalArea (z 0) (z 1) := by
  rw [fan.area_formula z hz]
  simp_rw [slack_eq, det_eq]
  norm_num [Fin.sum_univ_succ, slacks, rationalArea, show fan.prev = predIndex from rfl,
    predIndex]
  ring

theorem strict_rows (i j : Fin 5) :
    fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i := by
  rw [slack_eq]
  fin_cases i <;> fin_cases j <;> norm_num [slacks,vertex,succIndex]

theorem nonempty : (interior fan.body).Nonempty := by
  refine ⟨![0,0],(inside _).mpr ?_⟩
  intro i
  fin_cases i <;> norm_num [slacks]

theorem integer_coordinates (i : Fin 5) :
    vertex i = ![((ray i).1 : ℝ), ((ray i).2.1 : ℝ)] := by
  fin_cases i <;> norm_num [vertex,ray]

theorem primitive_edges (i : Fin 5) :
    let p := ray i
    let q := ray (succIndex i)
    Int.gcd (q.1-p.1) (q.2.1-p.2.1) = 1 := by
  fin_cases i <;> decide

theorem dual_eq (u : ℝ × Area.Plane) (i : Fin 5) :
    form (ray i) u = u.1 + Area.dot (fan.p i) u.2 := by
  fin_cases i <;> norm_num [form,ray,Area.dot,fan,vertex] <;> ring

set_option maxHeartbeats 6500000 in
theorem adjacency (u : ℝ × Area.Plane) (hu : u ∈ dual ray) (hn : u ≠ 0) :
    ∀ i j, form (ray i) u = 0 → form (ray j) u = 0 →
      i = j ∨ nextIndex i = j ∨ nextIndex j = i := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  norm_num [form,ray] at h0 h1 h2 h3 h4
  intro i j
  by_cases adj : i = j ∨ nextIndex i = j ∨ nextIndex j = i
  · exact fun _ _ => adj
  intro h k
  exfalso
  apply hn
  fin_cases i <;> fin_cases j <;> try exact False.elim (adj (by decide))
  all_goals norm_num [form,ray] at h k
  all_goals
    apply Prod.ext
    · change u.1 = 0
      linarith
    · apply Area.plane_ext
      · change u.2 0 = 0
        linarith
      · change u.2 1 = 0
        linarith

theorem all_faces : good ray nextIndex :=
  good_of_adjacent ray nextIndex completion adjacent_basis_det adjacency (by decide) (by decide)

theorem spans : Function.Bijective (combine (ray 0) (ray 1) (ray 4)) :=
  basis _ _ _ full_basis_det

theorem polygonData :
    good ray nextIndex ∧ Function.Bijective (combine (ray 0) (ray 1) (ray 4)) ∧
    fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧ Function.Injective vertex ∧
    (interior fan.body).Nonempty ∧
    (∀ i, vertex i = ![((ray i).1 : ℝ), ((ray i).2.1 : ℝ)]) ∧
    (∀ i, let p := ray i
          let q := ray (succIndex i)
          Int.gcd (q.1-p.1) (q.2.1-p.2.1) = 1) ∧
    (∀ i j, fan.slack i (vertex j) = 0 ↔ j = i ∨ j = succIndex i) ∧
    (∀ i j, j ≠ i → j ≠ succIndex i → 0 < fan.slack i (vertex j)) ∧
    (∀ z, z ∈ interior fan.body ↔ slacksPositive (z 0) (z 1)) ∧
    (∀ z ∈ interior fan.body, fan.polarArea z = rationalArea (z 0) (z 1)) := by
  refine ⟨all_faces, spans, rfl, fan.extreme, fan.inj, nonempty, integer_coordinates, primitive_edges,
    strict_rows, ?_, inside, formula⟩
  intro i j a b
  exact lt_of_le_of_ne (sub_nonneg.mpr (fan.support i j))
    (Ne.symm fun h => ((strict_rows i j).mp h).elim a b)

#print axioms polygonData
end PolarVolumes.Plus.Octic

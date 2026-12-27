import Results.PolarArea

/-! The exact integer hexagon and its cyclic fan. -/
noncomputable section
namespace PolarVolumes.HexagonFan
open PolarVolumes.Area

def vertex : Fin 6 → Plane :=
  ![![1,3], ![0,2], ![0,1], ![1,0], ![2,0], ![2,1]]

def outward : Fin 6 → Plane :=
  ![![-1,1], ![-1,0], ![-1,-1], ![0,-1], ![1,0], ![2,1]]

def predIndex : Fin 6 → Fin 6 := ![5,0,1,2,3,4]
def succIndex : Fin 6 → Fin 6 := ![1,2,3,4,5,0]

set_option maxHeartbeats 1400000 in
def fan : Fan (Fin 6) where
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

def slacks (x y : ℝ) : Fin 6 → ℝ := ![2+x-y,x,x+y-1,y,2-x,5-2*x-y]

theorem slack_eq (z : Plane) (i : Fin 6) :
    fan.slack i z = slacks (z 0) (z 1) i := by
  fin_cases i <;> norm_num [Fan.slack,fan,dot,vertex,outward,slacks] <;> ring

theorem det_eq (i : Fin 6) :
    wedge (fan.u (fan.prev i)) (fan.u i) = ![3,1,1,1,1,1] i := by
  fin_cases i <;> norm_num [fan,outward,wedge,predIndex]

end PolarVolumes.HexagonFan

import Wach.Witness
import Wach.Area

noncomputable section
namespace Wach.Witness
open Table
variable {K : Type*} [Field K] [CharZero K]

theorem quadEq (p : Cells K) :
    quad (W K).ratio p ↔ 5*p 0*p 2=8*p 1*p 3 := by
  rw [quad,ratio]
  field_simp

omit [CharZero K] in
theorem probabilities (x y : K) :
    (W K).prob (x,y) = fun i =>
      (![2*(1-x+2*y)*(5-x-2*y),(5-x-2*y)*(2*x-y),4*(2*x-y)*y,5*y*(1-x+2*y)] : Cells K) i /
        (2*(5-x+8*y)) := by
  funext i
  rw [Frame.prob,wA,wAi]

def Omitted (p : Cells K) (z : Pt K) (i : Fin 4) : Prop :=
  openPoint (W K).ratio p ∧ (W K).bary p = z ∧
  (W K).slack z i = 0 ∧ (W K).slack z (i+2) = 0 ∧
  ¬∃ x, (W K).Valid x ∧ (W K).prob x=p

theorem omitted_of_slacks (p : Cells K) (z : Pt K) (i : Fin 4)
    (hp : openPoint (W K).ratio p) (he : (W K).bary p = z)
    (a : (W K).slack z i = 0) (b : (W K).slack z (i+2) = 0) :
    Omitted p z i := by
  refine ⟨hp,he,a,b,?_⟩
  rw [(W K).image wInc wk_ne p,he]
  exact fun h => h.2 i a

theorem missing (K : Type*) [Field K] [CharZero K] :
    Omitted (![-8,10,-2,1] : Cells K) (5,0) 1 ∧
    Omitted (![-4,20/3,-8/3,1] : Cells K) (-1/3,-2/3) 0 := by
  constructor <;> apply omitted_of_slacks
  all_goals first
    | (refine ⟨(quadEq _).mpr ?_,?_,?_⟩
       · norm_num
       · norm_num [sum4]
       · intro i; fin_cases i <;> norm_num)
    | norm_num [Frame.bary,W,Fin.sum_univ_four,Frame.slack,dot]

namespace Historical
open PolarVolumes.Area

/- The named arrays are the data of RoundTwo.WGeometry in WFan.lean.
The local Fan model uses the same translated polar and Lebesgue measure. -/
def vertex : Fin 4 → Plane := ![![0,0],![1,0],![3,1],![1,2]]
def outward : Fin 4 → Plane := ![![0,-1],![1,-2],![1,2],![-2,1]]

set_option maxHeartbeats 1200000 in
def fan : Fan (Fin 4) where
  p := vertex
  u := outward
  prev := ![3,0,1,2]
  next := ![1,2,3,0]
  inj := by
    intro i j h
    have a := congrFun h 0
    have b := congrFun h 1
    fin_cases i <;> fin_cases j <;> (try rfl) <;> norm_num [vertex] at a <;> norm_num [vertex] at b
  rot := by
    intro i y
    fin_cases i <;> norm_num [wedge,PolarVolumes.Area.dot,vertex,outward] <;> ring
  ends := by decide
  face := by
    intro i
    fin_cases i <;> norm_num [PolarVolumes.Area.dot,vertex,outward]
  support := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [PolarVolumes.Area.dot,vertex,outward]
  pos := by
    intro i
    fin_cases i <;> norm_num [wedge,outward]

theorem legacyRows (i : Fin 4) :
    (W ℝ).v i = (vertex i 0, vertex i 1) ∧
    (W ℝ).w (i+1) = (-outward i 0,-outward i 1) ∧
    (W ℝ).k i = wedge (fan.u (fan.prev i)) (fan.u i) ∧
    (∀ j, ∃ m : ℤ, (m:ℝ) = vertex i j) ∧
    ∀ x y : ℝ, fan.slack i ![x,y] = (W ℝ).slack (x,y) (i+1) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · fin_cases i <;> norm_num [vertex,W]
  · fin_cases i <;> norm_num [outward,W]
  · rw [wk]
    fin_cases i <;> norm_num [fan,wedge,outward]
  · intro j
    refine ⟨(![![0,0],![1,0],![3,1],![1,2]] : Fin 4 → Fin 2 → ℤ) i j,?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [vertex]
  · intro x y
    rw [wslack]
    fin_cases i <;> norm_num [fan,Fan.slack,vertex,outward,PolarVolumes.Area.dot] <;> ring

theorem legacyArea (x y : ℝ) :
    (W ℝ).polarArea (x,y) = fan.polarArea ![x,y] ∧
    ((W ℝ).Inside (x,y) ↔ ![x,y] ∈ interior fan.body) ∧
    ((W ℝ).Inside (x,y) →
      fan.polarArea ![x,y]*y*(1-x+2*y)*(5-x-2*y)*(2*x-y)=5-x+8*y) := by
  have eq : (W ℝ).polarArea (x,y) = fan.polarArea ![x,y] := by
    have h : (W ℝ).shift (x,y) = fun i => fan.p i - ![x,y] := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Frame.polarArea_eq,h,Fan.polarArea,fan.polar_eq]
  refine ⟨eq,?_,?_⟩
  · rw [fan.interior_iff]
    constructor
    · exact fun h i => by rw [(legacyRows i).2.2.2.2]; exact h _
    · intro h i
      have e := h (i-1)
      rw [(legacyRows _).2.2.2.2,sub_add_cancel] at e
      exact e
  · intro h
    have hd : (W ℝ).D (x,y) ≠ 0 :=
      right_ne_zero_of_mul (((W ℝ).valid_iff _).mp ((W ℝ).interior_model wGenuine h).2.2.2.1)
    rw [← eq,Frame.area_formula _ wGenuine _ h,wA]
    calc
      _ = 2*(5-x+8*y) / (2*(W ℝ).D (x,y)) * (W ℝ).D (x,y) := by rw [wD]; ring
      _ = _ := by field_simp

end Historical
end Wach.Witness
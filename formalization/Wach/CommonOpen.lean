import Wach.R15_BOUNDARY
import Wach.ChartScores
import Wach.DataTransfer
import Wach.WGeometry

noncomputable section
namespace Wach.Frame
open MvPolynomial Table
variable {K : Type} [Field K] [CharZero K] (P : Frame K 4)
set_option maxHeartbeats 2400000

def commonFree := boundaryFree K *
  Quartic.test (X 0) (X 1) (X 3) (X 2) (X 4) (C P.chH) (C P.chI) (C P.chJ)

omit [CharZero K] in
theorem commonFree_eval (y : Fin 5 → K) :
    eval y P.commonFree = eval y (boundaryFree K) * P.fourTest (freeCoords y) := by
  rw [commonFree,map_mul,Quartic.map_test]
  simp [fourTest,freeCoords]

def pairPoly (i : Fin 4) : Obs K :=
  C (P.coeff i) * (X (i+1)*C (P.slack (P.v (i+1)) i) + X (i+2)*C (P.slack (P.v (i+2)) i))

def scorePoly : Obs K :=
  let t := ∑ i : Fin 4, (X i : Obs K)
  let r := X 0 + X 1
  let s := X 0 + X 3
  let d := C P.ratio
  t*r*s*(t-r)*(t-s)*((t+(d-1)*(r+s))^2+4*d*(1-d)*r*s) *
    ∏ i, (P.pairPoly i + P.pairPoly (i+2))

omit [CharZero K] in
theorem scorePoly_eval (y : Fin 4 → K) :
    eval y P.scorePoly = P.dataTest y := by
  simp [scorePoly,dataTest,coeffDelta,Table.row,Table.col,total,pairPoly,evalPair]

def commonData := P.localDataPoly * P.scorePoly

def commonPolygon := P.transverseRows ∧ P.fourTest (1,fun _ => 1) ≠ 0

theorem bothOpen (h : P.Proper) (ht : P.commonPolygon) (hu : P.dataTest (fun _ => 1) ≠ 0) :
    eval (fun _ => 1) P.commonFree ≠ 0 ∧ ∃ y, eval y P.commonData ≠ 0 := by
  refine ⟨?_,?_⟩
  · rw [commonFree_eval,boundaryFree_eval]
    exact mul_ne_zero (mul_ne_zero free_witness (sub_ne_zero.mpr polar_active.2.2)) ht.2
  · have hn : P.scorePoly ≠ 0 := by
      intro e
      rw [← scorePoly_eval,e,map_zero] at hu
      exact hu rfl
    obtain ⟨y,a,b⟩ := P.localData_ne h ht.1 _ hn
    exact ⟨y, by rw [commonData,map_mul]; exact mul_ne_zero a b⟩

omit [CharZero K] in
theorem param_eq (h : P.Proper) (u : Cells K) :
    P.validZeros (dataWeights u) = {x | P.paramCrit u x} := by
  ext x
  exact and_congr_right fun hx => P.data_iff h u x hx

open Witness
theorem commonSample : (W K).commonPolygon := by
  constructor
  · intro i
    fin_cases i <;> norm_num [W,det]
  · have h : (W K).chH = 4/40 := by
      norm_num [chH,area0,crossing,atSlacks,beta,W,slack,k,det,dot]
    have i : (W K).chI = 1/40 := by
      norm_num [chI,areaU,area0,crossing,atSlacks,du,alpha,beta,W,slack,k,det,dot]
    have j : (W K).chJ = -3/40 := by
      norm_num [chJ,areaV,area0,crossing,atSlacks,dv,alpha,beta,W,slack,k,det,dot]
    rw [fourTest,h,i,j]
    exact Quartic.witness K

end Wach.Frame

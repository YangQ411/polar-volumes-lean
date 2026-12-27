import Wach.WGeometry
import Wach.WData
import Wach.WControl1
import Wach.WControl2
import Wach.WPolar
import Wach.R14_DOMINANCE
import Wach.R13_STATISTICAL_OPEN

/-! The x coordinate is the first coordinate of the original affine frame.
The arithmetic degree of the historical minimum is a separate result. -/

noncomputable section
namespace Wach
open Table Polynomial
namespace Witness
variable {K : Type*} [Field K] [CharZero K]

theorem basepoint : (W K).Valid (1,1) := by
  rw [Frame.valid_iff,wA,wD]
  norm_num

theorem model (p : Cells K) :
    ((W K).modelOpen p ↔ openPoint (W K).ratio p) ∧
    (ConeClosure (W K).rationalImage p ↔ 5*p 0*p 2 = 8*p 1*p 3) := by
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨a,b,_⟩ := R14_DOMINANCE (W K) wInc wk_ne ⟨_,basepoint⟩ p
  exact ⟨by rw [Frame.modelOpen,b,openPoint,and_assoc],a.trans (quadEq p)⟩

theorem realCone (p : Cells ℂ) :
    ConeClosure (W ℝ).realImage p ↔ 5*p 0*p 2 = 8*p 1*p 3 := by
  rw [(R13_STATISTICAL_OPEN (W ℝ) wGenuine).1 p,Frame.complexFrame,wMap]
  exact (model p).2

theorem omittedOpen (K : Type*) [Field K] [CharZero K] :
    (W K).modelOpen ![-8,10,-2,1] ∧ (W K).modelOpen ![-4,20/3,-8/3,1] := by
  exact ⟨(model _).1.mpr (missing K).1.1,(model _).1.mpr (missing K).2.1⟩

theorem likelihood [IsAlgClosed K] :
    (W K).dataTest (fun _ => 1) ≠ 0 ∧ ∀ u, (W K).dataTest u ≠ 0 →
      {p | (W K).modelOpen p ∧ crit (W K).ratio u p}.encard = 2 ∧
      {x | (W K).paramCrit u x}.encard = 2 := by
  simp_rw [fun p => (model p).1]
  exact generic

end Witness

open Witness Witness.Historical

theorem R14_WITNESS (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (W ℝ).Genuine ∧ (W ℚ).Genuine ∧ (W K).k = ![2,1,4,5] ∧
    (∀ x y : K, (W K).A (x,y) = 2*(5-x+8*y) ∧
      (W K).D (x,y) = (2*x-y)*y*(1-x+2*y)*(5-x-2*y) ∧
      (W K).prob (x,y) = fun i =>
        (![2*(1-x+2*y)*(5-x-2*y),(5-x-2*y)*(2*x-y),4*(2*x-y)*y,5*y*(1-x+2*y)] : Cells K) i /
          (2*(5-x+8*y))) ∧
    (∀ i, (W ℝ).v i = (vertex i 0,vertex i 1) ∧
      (W ℝ).w (i+1) = (-outward i 0,-outward i 1) ∧
      (W ℝ).k i = PolarVolumes.Area.wedge (fan.u (fan.prev i)) (fan.u i) ∧
      (∀ j, ∃ m : ℤ, (m:ℝ) = vertex i j) ∧
      ∀ x y : ℝ, fan.slack i ![x,y] = (W ℝ).slack (x,y) (i+1)) ∧
    (∀ x y : ℝ, (W ℝ).polarArea (x,y) = fan.polarArea ![x,y] ∧
      ((W ℝ).Inside (x,y) ↔ ![x,y] ∈ interior fan.body) ∧
      ((W ℝ).Inside (x,y) →
        fan.polarArea ![x,y]*y*(1-x+2*y)*(5-x-2*y)*(2*x-y)=5-x+8*y)) ∧
    (∀ p : Cells ℂ, ConeClosure (W ℝ).realImage p ↔ 5*p 0*p 2 = 8*p 1*p 3) ∧
    (∀ p, ((W K).modelOpen p ↔ openPoint (W K).ratio p) ∧
      (ConeClosure (W K).rationalImage p ↔ 5*p 0*p 2 = 8*p 1*p 3)) ∧
    ((W K).dataTest (fun _ => 1) ≠ 0 ∧ ∀ u, (W K).dataTest u ≠ 0 →
      {p | (W K).modelOpen p ∧ crit (W K).ratio u p}.encard = 2 ∧
      {x | (W K).paramCrit u x}.encard = 2) ∧
    DataSolution (![2,3,5,7] : Cells K) (867*X^2-4505*X+4868) (fun x => 44/17-x) ∧
    Solution {z : Pt K | polarCrit z} (81*X^4-639*X^3+1573*X^2-1201*X+58)
      (fun x => 27*x^3/64-81*x^2/32+719*x/192-53/96) 4 ∧
    DataSolution (![11,101,13,19] : Cells K) (2592*X^2-12204*X+10925) (fun x => 35/24-x) ∧
    DataSolution (![23,7,19,47] : Cells K) (72*X^2-327*X+283) (fun x => 7/3-x) ∧
    ((W K).modelOpen ![-8,10,-2,1] ∧ (W K).modelOpen ![-4,20/3,-8/3,1]) ∧
    Omitted (![-8,10,-2,1] : Cells K) (5,0) 1 ∧
    Omitted (![-4,20/3,-8/3,1] : Cells K) (-1/3,-2/3) 0 :=
  ⟨wGenuine,wGenuine,wk,fun x y => ⟨wA x y,wD x y,probabilities x y⟩,
    legacyRows,legacyArea,realCone,model,likelihood,Data.result,Polar.result,
    Control1.result,Control2.result,omittedOpen K,missing K⟩

end Wach
import Wach.Statistics
import Wach.R13_MODEL
import Wach.R13_PRECISION

noncomputable section
namespace Wach
namespace Frame
open Table
variable {K : Type*} [Field K] (P : Frame K 4)

def ratio := (P.k 0*P.k 2)/(P.k 1*P.k 3)

theorem ratio_ne (hk : ∀ i, P.k i ≠ 0) : P.ratio ≠ 0 :=
  div_ne_zero (mul_ne_zero (hk 0) (hk 2)) (mul_ne_zero (hk 1) (hk 3))

theorem plucker (hs : P.sense ≠ 0) (hk : ∀ i, P.k i ≠ 0) :
    P.ratio = 1 ↔ det (P.w 0) (P.w 2)=0 ∨ det (P.w 1) (P.w 3)=0 := by
  rw [ratio,div_eq_iff (mul_ne_zero (hk 1) (hk 3)),one_mul,← sub_eq_zero]
  have e : P.k 0*P.k 2-P.k 1*P.k 3 =
      P.sense^2 * (det (P.w 0) (P.w 2)*det (P.w 1) (P.w 3)) := by
    unfold k det
    rw [show (3:Fin 4)+1=0 by decide]
    rw [show (0:Fin 4)+1=1 by decide,show (1:Fin 4)+1=2 by decide,show (2:Fin 4)+1=3 by decide]
    ring
  rw [e,mul_eq_zero]
  simp [hs]

theorem fourAi (x : Pt K) (i : Fin 4) :
    P.Ai x i = P.k i * (P.slack x (i+2) * P.slack x (i+3)) := by
  have e : others i = {i+2,i+3} := by fin_cases i <;> decide
  have n : i+2 ≠ i+3 := by fin_cases i <;> decide
  simp [Ai,e,n]

theorem containment (hk : ∀ i, P.k i ≠ 0) {x : Pt K} (h : P.Valid x) :
    openPoint P.ratio (P.prob x) := by
  refine ⟨?_,P.partition h.2, fun i => div_ne_zero (P.Ai_ne hk h i) h.2⟩
  have hk1 := hk 1
  have hk3 := hk 3
  have hA := h.2
  unfold quad prob ratio
  simp only [fourAi]
  norm_num
  field_simp
  <;> ring

end Frame
end Wach

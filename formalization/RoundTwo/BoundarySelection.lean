import RoundTwo.CyclicRestriction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Cyclic

/-- Intersect the row-slot hyperplane with the complement of the line through the neighbors.
This works at Z = 0 as well as in either affine coordinate direction. -/
theorem select_row {k : Type} [Field k] (p q : k × k) (x : Fin 3 → k)
    (hd : Cyclic.det p q ≠ 0) (hp : eval x (Cyclic.L p) ≠ 0)
    (hx : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    ∃ r : k × k, eval x (Cyclic.L r) = 0 ∧ Cyclic.tri p r q ≠ 0 := by
  have ex : ∃ r : k × k, eval x (Cyclic.L r) = 0 := by
    rcases hx with h|h
    · refine ⟨(x 2 / x 0,0),?_⟩
      simp [Cyclic.L,h]
    · refine ⟨(0,x 2 / x 1),?_⟩
      simp [Cyclic.L,h]
  obtain ⟨r,hr⟩ := ex
  by_contra! h
  let s := (r.1 - x 1,r.2 + x 0)
  have hs : eval x (Cyclic.L s) = 0 := by
    simp only [Cyclic.L,s,map_sub,map_add,map_mul,eval_C,eval_X] at hr ⊢
    linear_combination hr
  have ht := h r hr
  have hu := h s hs
  apply mul_ne_zero hd hp
  simp only [Cyclic.L,Cyclic.tri,Cyclic.det,s,map_sub,map_add,map_mul,eval_C,eval_X] at hr ht hu ⊢
  linear_combination (p.1*q.2-p.2*q.1) * hr + (p.1*x 0 + p.2*x 1) * ht +
    (p.1*r.2-p.2*r.1) * (ht-hu)

end RoundTwo.Boundary

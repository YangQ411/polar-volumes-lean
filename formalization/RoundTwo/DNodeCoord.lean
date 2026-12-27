import RoundTwo.DBase
import Mathlib.Tactic.FieldSimp

/-! # Affine coordinates of a transverse node -/
noncomputable section
namespace RoundTwo.DNode

open MvPolynomial Gen Cyclic

variable {n : ℕ} {k : Type} [Field k]
local notation "S" => MvPolynomial (Fin 2) k

def h (i j : Index n) : ℕ := if Adj i j then 1 else 2

def J (a : Index n → k × k) (i j : Index n) : Ideal S :=
  Ideal.span {l (a i) ^ h i j, l (a j) ^ h i j}

def unchart (a b : k × k) (u v : k) : Fin 2 → k :=
  ![((1-u)*b.2-(1-v)*a.2) / det a b, (a.1*(1-v)-b.1*(1-u)) / det a b]

theorem unchart_eval {a b : k × k} (hd : det a b ≠ 0) (x : Fin 2 → k) :
    unchart a b (eval x (l a)) (eval x (l b)) = x := by
  funext i
  fin_cases i <;> simp [unchart,l] <;> field_simp <;> unfold det <;> ring

theorem eval_unchart {a b : k × k} (hd : det a b ≠ 0) (u v : k) :
    eval (unchart a b u v) (l a) = u ∧ eval (unchart a b u v) (l b) = v := by
  constructor <;> simp [unchart,l] <;> field_simp <;> unfold det <;> ring

def cross (a : Index n → k × k) (i j : Index n) := unchart (a i) (a j) 0 0

variable {a : Index n → k × k}

theorem left (ha : General a) (i j : Index n) (hij : i ≠ j) :
    eval (cross a i j) (l (a i)) = 0 := (eval_unchart (ha.pair i j hij) 0 0).1

theorem right (ha : General a) (i j : Index n) (hij : i ≠ j) :
    eval (cross a i j) (l (a j)) = 0 := (eval_unchart (ha.pair i j hij) 0 0).2

theorem unique (ha : General a) (i j : Index n) (hij : i ≠ j) (x : Fin 2 → k)
    (hi : eval x (l (a i)) = 0) (hj : eval x (l (a j)) = 0) : x = cross a i j := by
  simpa only [hi,hj,cross] using (unchart_eval (ha.pair i j hij) x).symm

theorem third (ha : General a) (i j : Index n) (hij : i ≠ j) (r : Index n)
    (hri : r ≠ i) (hrj : r ≠ j) : eval (cross a i j) (l (a r)) ≠ 0 := by
  intro he
  let x := cross a i j
  have h := congrArg ((eval x).comp Zchart) (triangle_linear (a i) (a j) (a r))
  apply ha.tri i j r hij hri hrj
  simp only [RingHom.comp_apply, map_sub, map_add, map_mul, Zchart_L,
    left ha i j hij, right ha i j hij, he, x, mul_zero, add_zero, sub_zero] at h
  simpa [Zchart] using h

end RoundTwo.DNode

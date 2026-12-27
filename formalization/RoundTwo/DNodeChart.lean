import RoundTwo.Jets
import RoundTwo.Cyclic
import Mathlib.Tactic.LinearCombination

/-! # Inverting the affine chart over arbitrary test algebras -/
noncomputable section
namespace RoundTwo.DNode
open MvPolynomial Cyclic

variable {k : Type} [Field k]
local notation "S" => MvPolynomial (Fin 2) k

variable {R : Type} [CommRing R] [Algebra k R]

def chartMap (a b : k × k) (u v : R) : S →ₐ[k] R :=
  let c := algebraMap k R
  aeval (R := k) ![c (det a b)⁻¹ * ((1-u)*c b.2-(1-v)*c a.2),
    c (det a b)⁻¹ * (c a.1*(1-v)-c b.1*(1-u))]

variable {a b : k × k}

theorem det_unit (hd : det a b ≠ 0) :
    algebraMap k R (det a b)⁻¹ *
      (algebraMap k R a.1 * algebraMap k R b.2 - algebraMap k R a.2 * algebraMap k R b.1) = 1 := by
  rw [← map_mul, ← map_mul, ← map_sub]
  change algebraMap k R (det a b)⁻¹ * algebraMap k R (det a b) = _
  rw [← map_mul, inv_mul_cancel₀ hd, map_one]

theorem chartMap_left (hd : det a b ≠ 0) (u v : R) : chartMap a b u v (l a) = u := by
  have h := det_unit (R := R) hd
  simp [chartMap,l]
  linear_combination (u-1) * h

theorem chartMap_right (hd : det a b ≠ 0) (u v : R) : chartMap a b u v (l b) = v := by
  have h := det_unit (R := R) hd
  simp [chartMap,l]
  linear_combination (v-1) * h

theorem chartMap_recover (hd : det a b ≠ 0) (f : S →ₐ[k] R) :
    chartMap a b (f (l a)) (f (l b)) = f := by
  have h := det_unit (R := R) hd
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [chartMap,l, C_eq_algebraMap,-MvPolynomial.algebraMap_eq]
    linear_combination f (X 0) * h
  · simp [chartMap,l, C_eq_algebraMap,-MvPolynomial.algebraMap_eq]
    linear_combination f (X 1) * h

theorem map_ext (hd : det a b ≠ 0) {f g : S →ₐ[k] R}
    (ha : f (l a) = g (l a)) (hb : f (l b) = g (l b)) : f = g := by
  calc
    f = chartMap a b (f (l a)) (f (l b)) := (chartMap_recover hd f).symm
    _ = chartMap a b (g (l a)) (g (l b)) := by rw [ha,hb]
    _ = g := chartMap_recover hd g

end RoundTwo.DNode

import Wach.R13_MODEL
import Mathlib.Algebra.DualNumber

noncomputable section
namespace Wach
open TrivSqZeroExt
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

def jet (x d : Pt K) : Pt (DualNumber K) := ((x.1, d.1), (x.2, d.2))

def quotientDot (a b da db : K) : K := (da*b - a*db) / b^2

def normalizedDot (a da : Fin n → K) (i : Fin n) :=
  quotientDot (a i) (total a) (da i) (total da)

theorem normalizedDot_sum (a da : Fin n → K) : total (normalizedDot a da) = 0 := by
  unfold normalizedDot quotientDot total
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    mul_comm, sub_self, zero_div]

namespace Frame
variable (P : Frame K n)

def dual : Frame (DualNumber K) n := P.map (inlHom K K)

def dAi (x d : Pt K) (i : Fin n) := snd (P.dual.Ai (jet x d) i)

def dA (x d : Pt K) := snd (P.dual.A (jet x d))

def dD (x d : Pt K) := snd (P.dual.D (jet x d))

def dp (x d : Pt K) := normalizedDot (P.Ai x) (P.dAi x d)

theorem dual_slack (x d : Pt K) (i : Fin n) :
    P.dual.slack (jet x d) i = ((P.slack x i, dot (P.w i) d) : DualNumber K) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change 0 + ((P.w i).1 * d.1 + 0*x.1 + ((P.w i).2 * d.2 + 0*x.2)) = _
    simp [dot]

theorem dual_k (i : Fin n) : P.dual.k i = inl (P.k i) := P.map_k _ _

theorem dual_prod (x d : Pt K) (s : Finset (Fin n)) :
    fst (∏ j ∈ s, P.dual.slack (jet x d) j) = ∏ j ∈ s, P.slack x j := by
  change (fstHom K K K) _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => rfl

theorem dual_Ai (x d : Pt K) (i : Fin n) : fst (P.dual.Ai (jet x d) i) = P.Ai x i := by
  rw [Ai, fst_mul, P.dual_k, fst_inl, P.dual_prod]
  rfl

theorem dual_A (x d : Pt K) : fst (P.dual.A (jet x d)) = P.A x := by
  rw [A, fst_sum]
  exact Finset.sum_congr rfl fun i _ => P.dual_Ai x d i

theorem dA_sum (x d : Pt K) : P.dA x d = total (P.dAi x d) := by
  rw [dA, A, snd_sum]
  rfl

end Frame
end Wach

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Cyclic polygons and Wachspress coordinates. Facet i joins v(i−1) to v(i).
The orientation sign is carried across field extensions, with no ordering on ℂ. -/

noncomputable section
namespace Wach

abbrev Pt (K : Type*) := K × K

structure Frame (K : Type*) (n : ℕ) where
  v : Fin n → Pt K
  w : Fin n → Pt K
  c : Fin n → K
  sense : K

variable {K : Type*} [CommRing K] {n : ℕ} [NeZero n]

def det (u v : Pt K) := u.1 * v.2 - u.2 * v.1

def dot (u v : Pt K) := u.1 * v.1 + u.2 * v.2

def others (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase (i+1)

namespace Frame
variable (P : Frame K n)

def slack (x : Pt K) (i : Fin n) := P.c i + dot (P.w i) x

def k (i : Fin n) := P.sense * det (P.w i) (P.w (i+1))

def D (x : Pt K) := ∏ i, P.slack x i

def Ai (x : Pt K) (i : Fin n) := P.k i * ∏ j ∈ others i, P.slack x j

def A (x : Pt K) := ∑ i, P.Ai x i

def prob {L : Type*} [Field L] (Q : Frame L n) (x : Pt L) (i : Fin n) := Q.Ai x i / Q.A x

def Valid (x : Pt K) : Prop := (∀ i, P.slack x i ≠ 0) ∧ P.A x ≠ 0

def Incident : Prop := ∀ i, P.slack (P.v i) i = 0 ∧ P.slack (P.v i) (i+1) = 0

def bary (p : Fin n → K) : Pt K := (∑ i, p i * (P.v i).1, ∑ i, p i * (P.v i).2)

def map {L : Type*} [CommRing L] (f : K →+* L) : Frame L n where
  v i := (f (P.v i).1, f (P.v i).2)
  w i := (f (P.w i).1, f (P.w i).2)
  c i := f (P.c i)
  sense := f P.sense

variable [LinearOrder K] [IsStrictOrderedRing K]

def Inside (x : Pt K) : Prop := ∀ i, 0 < P.slack x i

structure Genuine : Prop where
  size : 3 ≤ n
  orientation : P.sense = 1 ∨ P.sense = -1
  incident : P.Incident
  strict : ∀ i j, j ≠ i → j ≠ i+1 → 0 < P.slack (P.v i) j
  turn : ∀ i, 0 < P.k i

end Frame

def total (u : Fin n → K) := ∑ i, u i

def dataWeights (u : Fin n → K) : K × (Fin n → K) :=
  (-total u, fun i => -total u + u (i-1) + u i)

variable {L : Type*} [Field L]

def score (u p dp : Fin n → L) := ∑ i, u i * (dp i / p i)

def homogeneousScore (u q dq : Fin n → L) :=
  score u q dq - total u * (total dq / total q)

end Wach

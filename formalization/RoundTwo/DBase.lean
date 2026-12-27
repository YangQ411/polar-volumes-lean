import RoundTwo.ClearingParameters
import RoundTwo.CyclicDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
namespace RoundTwo.Gen
open MvPolynomial PolarVolumes.Incidence

abbrev Index (n : ℕ) := Fin (n+3)
abbrev σ (n : ℕ) := finRotate (n+3)
abbrev Params (n : ℕ) := Poly ℚ (Index n)
abbrev K (n : ℕ) := FractionRing (Params n)
def rows (n : ℕ) : Index n → K n × K n :=
  Cyclic.specialize (variablePair ℚ) (algebraMap (Params n) (K n))

variable {n : ℕ} {k : Type} [Field k] [CharZero k] (a : Index n → k × k)
abbrev N := Cyclic.N (σ n) a 0
abbrev D := Cyclic.D a
abbrev F (j : Fin 2) := Cyclic.F (σ n) a 0 j
abbrev Fh (j : Fin 3) := Cyclic.Fh (σ n) a 0 j
abbrev I := Ideal.span ({F a 0, F a 1} : Set (MvPolynomial (Fin 2) k))
abbrev A := MvPolynomial (Fin 2) k ⧸ I a
abbrev nd : A a := Ideal.Quotient.mk (I a) (N a * D a)
abbrev Valid := Localization.Away (nd a)
def Adj (i j : Index n) := j = σ n i ∨ i = σ n j
instance (i j : Index n) : Decidable (Adj i j) := by unfold Adj; infer_instance

structure General : Prop where
  pair : ∀ i j, i ≠ j → Cyclic.det (a i) (a j) ≠ 0
  tri : ∀ i j l, i ≠ j → l ≠ i → l ≠ j → Cyclic.tri (a i) (a j) (a l) ≠ 0

structure Boundary : Prop where
  general : General a
  infinity : ∀ x : Fin 3 → AlgebraicClosure k, x 2 = 0 →
    aeval x (Fh a 0) = 0 → aeval x (Fh a 1) = 0 → x = 0
  singular : ∀ x : Fin 2 → AlgebraicClosure k, aeval x (D a) ≠ 0 →
    aeval x (F a 0) = 0 → aeval x (F a 1) = 0 → aeval x (N a) ≠ 0
  poles : ∀ x : Fin 2 → AlgebraicClosure k,
    (aeval x (D a) = 0 ∧ aeval x (F a 0) = 0 ∧ aeval x (F a 1) = 0) ↔
    ∃ i j, i ≠ j ∧ aeval x (Cyclic.l (a i)) = 0 ∧ aeval x (Cyclic.l (a j)) = 0

end RoundTwo.Gen

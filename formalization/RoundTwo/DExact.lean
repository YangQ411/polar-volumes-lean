import RoundTwo.DDecompose
import RoundTwo.DNodeLocal
import RoundTwo.Boundary

/-! # Total, crossing and residual dimensions over the full parameter field -/
noncomputable section
namespace RoundTwo.Lengths
open MvPolynomial Gen PolarVolumes.Incidence
open scoped TensorProduct

theorem budget_identity (n : ℕ) :
    Loss.J₀ (n+3) + budget (n+3) = (2*(n+3)-4)^2 := by
  have h : 2 * ((n+3)*n/2) = (n+3)*n := by
    rcases Nat.even_or_odd n with ⟨t,ht⟩ | ⟨t,ht⟩
    · rw [ht]; ring_nf; omega
    · rw [ht]; ring_nf; omega
  unfold Loss.J₀ budget
  rw [show n+3-3=n by omega, show 2*(n+3)-4=2*n+2 by omega]
  ring_nf at h ⊢
  omega

theorem table :
    [3,4,5,6,7,8,9,10,11,12].map budget = [1,4,11,22,37,56,79,106,137,172] := by
  decide

variable {n : ℕ} {k : Type} [Field k] [CharZero k] (a : Index n → k × k)

/-- All localizations are taken at the actual evaluation ideals in the affine quotient. -/
structure Exact : Prop where
  general : General a
  finite : Module.Finite k (A a)
  total : Module.finrank k (A a) = (2*(n+3)-4)^2
  distinct : Function.Injective (DPair.point a)
  nodes : ∀ (i j : Index n) (hij : i ≠ j),
    (DNode.place general hij).IsMaximal ∧
    Nonempty ((A a ⧸ DNode.place general hij) ≃ₐ[k] k) ∧
    Nonempty (Localization.AtPrime (DNode.place general hij) ≃ₐ[k]
      (MvPolynomial (Fin 2) k ⧸ DNode.J a i j)) ∧
    Module.Finite k (Localization.AtPrime (DNode.place general hij)) ∧
    Module.finrank k (Localization.AtPrime (DNode.place general hij)) =
      (if Adj i j then 1 else 4)
  product : Nonempty (A a ≃ₐ[k]
    ((∀ p, MvPolynomial (Fin 2) k ⧸ DPair.ideals a p) × Valid a))
  finiteValid : Module.Finite k (Valid a)
  accounting : Module.finrank k (A a) =
    (n+3) + 4*((n+3)*n/2) + Module.finrank k (Valid a)

theorem exact_of_boundary (hb : Gen.Boundary a) : Exact a := by
  obtain ⟨hf,hd⟩ := Affine.total hb
  obtain ⟨e,fin,eq⟩ := DPair.decomposition hb
  exact ⟨hb.general,hf,hd,DPair.distinct hb.general,DNode.local_length hb.general,
    e,fin,by simpa only [Loss.J₀,Nat.add_sub_cancel] using eq⟩

theorem valid_rank (ha : Exact a) : Module.finrank k (Valid a) = budget (n+3) := by
  have h := ha.accounting
  rw [ha.total, ← budget_identity] at h
  unfold Loss.J₀ at h
  rw [Nat.add_sub_cancel] at h
  exact (Nat.add_left_cancel h).symm

theorem parameter (n : ℕ) :
    algebraMap (Params n) (K n) = (tupleEval ℚ (rows n)).toRingHom := by
  ext ⟨i,b⟩
  all_goals cases b <;> simp [tupleEval,rows,Cyclic.specialize,variablePair]

end RoundTwo.Lengths

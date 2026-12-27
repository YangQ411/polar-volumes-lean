import RoundTwo.DNode
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Localizing the full affine critical algebra at the crossing -/
noncomputable section
namespace RoundTwo.DNode
open MvPolynomial Gen

variable {n : ℕ} {k : Type} [Field k] [CharZero k] {a : Index n → k × k} {i j : Index n}
local notation "S" => MvPolynomial (Fin 2) k

def project (ha : General a) (hij : i ≠ j) : A a →ₐ[k] S ⧸ J a i j :=
  Ideal.Quotient.factorₐ k (node ha i j hij).1

def value (ha : General a) (hij : i ≠ j) : A a →ₐ[k] k :=
  (residue ha hij).comp (project ha hij)

theorem value_mk (ha : General a) (hij : i ≠ j) (f : S) :
    value ha hij (Ideal.Quotient.mk (I a) f) = eval (cross a i j) f :=
  residue_mk ha hij f

theorem value_surjective (ha : General a) (hij : i ≠ j) : Function.Surjective (value ha hij) := by
  intro z
  exact ⟨Ideal.Quotient.mk (I a) (C z), by rw [value_mk,eval_C]⟩

def place (ha : General a) (hij : i ≠ j) : Ideal (A a) := RingHom.ker (value ha hij)

theorem maximal (ha : General a) (hij : i ≠ j) : (place ha hij).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (value_surjective ha hij)

instance prime (ha : General a) (hij : i ≠ j) : (place ha hij).IsPrime :=
  (maximal ha hij).isPrime

theorem denominators (ha : General a) (hij : i ≠ j) (y : (place ha hij).primeCompl) :
    IsUnit (project ha hij y) := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (y : A a)
  rw [← hp]
  apply (unit ha i j hij p).mpr
  rw [← value_mk ha hij, hp]
  exact y.property

theorem torsion (ha : General a) (hij : i ≠ j) {x y : A a}
    (he : project ha hij x = project ha hij y) :
    ∃ c : (place ha hij).primeCompl, (c : A a) * x = (c : A a) * y := by
  have hz : project ha hij (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (x-y)
  rw [← hp] at hz
  change Ideal.Quotient.mk (J a i j) p = 0 at hz
  obtain ⟨_,T,hT,hm⟩ := certificate ha hij
  have hg : Ideal.Quotient.mk (I a) T ∈ (place ha hij).primeCompl := by
    change value ha hij (Ideal.Quotient.mk (I a) T) ≠ 0
    rwa [value_mk]
  refine ⟨⟨_,hg⟩,?_⟩
  rw [← sub_eq_zero, ← mul_sub, ← hp]
  change Ideal.Quotient.mk (I a) T * Ideal.Quotient.mk (I a) p = _
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
  exact hm p (Ideal.Quotient.eq_zero_iff_mem.mp hz)

theorem localization (ha : General a) (hij : i ≠ j) :
    letI : Algebra (A a) (S ⧸ J a i j) := (project ha hij).toRingHom.toAlgebra
    IsLocalization.AtPrime (S ⧸ J a i j) (place ha hij) := by
  let _ : Algebra (A a) (S ⧸ J a i j) := (project ha hij).toRingHom.toAlgebra
  apply (isLocalization_iff _ _).mpr
  refine ⟨denominators ha hij,?_,fun {_ _} he => torsion ha hij he⟩
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨⟨Ideal.Quotient.mk (I a) p, 1⟩,?_⟩
  rw [Submonoid.coe_one,map_one,mul_one]
  rfl

def atEquiv (ha : General a) (hij : i ≠ j) :
    Localization.AtPrime (place ha hij) ≃ₐ[k] (S ⧸ J a i j) := by
  letI : Algebra (A a) (S ⧸ J a i j) := (project ha hij).toRingHom.toAlgebra
  letI : IsLocalization.AtPrime (S ⧸ J a i j) (place ha hij) := localization ha hij
  letI : IsScalarTower k (A a) (S ⧸ J a i j) :=
    IsScalarTower.of_algebraMap_eq fun c => ((project ha hij).commutes c).symm
  exact (IsLocalization.algEquiv (place ha hij).primeCompl
    (Localization.AtPrime (place ha hij)) (S ⧸ J a i j)).restrictScalars k

theorem local_length (ha : General a) (i j : Index n) (hij : i ≠ j) :
    (place ha hij).IsMaximal ∧ Nonempty ((A a ⧸ place ha hij) ≃ₐ[k] k) ∧
    Nonempty (Localization.AtPrime (place ha hij) ≃ₐ[k] (S ⧸ J a i j)) ∧
    Module.Finite k (Localization.AtPrime (place ha hij)) ∧
    Module.finrank k (Localization.AtPrime (place ha hij)) = (if Adj i j then 1 else 4) := by
  let e := (atEquiv ha hij).toLinearEquiv
  obtain ⟨hfin,hd⟩ := dimension ha hij
  exact ⟨maximal ha hij,⟨Ideal.quotientKerAlgEquivOfSurjective (value_surjective ha hij)⟩,
    ⟨atEquiv ha hij⟩,Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.trans hd⟩

end RoundTwo.DNode
